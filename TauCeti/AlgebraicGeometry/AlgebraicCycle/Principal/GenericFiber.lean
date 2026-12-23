/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AlgebraicCycle.Principal.Degree
public import TauCeti.AlgebraicGeometry.Fibers.Stalk
public import TauCeti.AlgebraicGeometry.Fibers.Composition
import TauCeti.AlgebraicGeometry.Fibers.Dimension.Basic
import TauCeti.AlgebraicGeometry.Morphisms.FiniteType.Over
import TauCeti.AlgebraicGeometry.ResidueDegree
import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.Order
import scripts.DocRoles

set_option doc.verso true

/-!
# Pushforward of principal cycles along morphisms with positive-dimensional fibres

Let $`f : X \longrightarrow Y` be a proper dominant morphism of integral schemes, with $`Y` locally
of finite type over a field $`k`, and with $`Y` of smaller dimension than $`X`. Then for a nonzero
rational function $`r` on $`X`, the pushforward of its principal cycle along $`f`, with
residue-degree weights, vanishes: $`f_* \operatorname{div}(r) = 0`
({forward}`AlgebraicGeometry.Scheme.Hom.map_height_div_eq_zero`; Fulton, _Intersection Theory_,
Proposition 1.4(a)). Together with
{name (scope := "TauCeti.AlgebraicGeometry.AlgebraicCycle.Principal.Norm")}`AlgebraicGeometry.Scheme.Hom.map_height_div_eq_div_norm`,
the case of equal dimensions, this computes the pushforward of every principal cycle along a proper
dominant morphism.

The cycle $`\operatorname{div}(r)` lives on the points of codimension one of $`X`, of dimension
$`\dim X - 1`, and the pushforward with residue-degree weights only sees the points whose closure
has the dimension of the closure of their image. Hence $`f_* \operatorname{div}(r)` vanishes when
$`\dim Y < \dim X - 1`, and when $`\dim Y = \dim X - 1` it is a multiple of the generic point
$`\eta` of $`Y`. Its coefficient at $`\eta` is read on the fibre $`X_{\eta} = f^{-1}(\eta)` over the
function field $`\kappa(\eta)` of $`Y`
({forward}`AlgebraicGeometry.Scheme.Hom.map_height_div_apply_genericPoint`): this fibre is integral,
has the local rings of $`X` ({name}`AlgebraicGeometry.Scheme.Hom.isIso_stalkMap_fiberι`), so the
orders of $`r` on it are those on $`X`, and the residue degrees over $`\kappa(\eta)` are those of
$`f`. Thus the coefficient is the degree of the principal cycle of $`r` on $`X_{\eta}`, a proper
integral curve over $`\kappa(\eta)`, which vanishes by
{name}`TauCeti.AlgebraicGeometry.AlgebraicCycle.degree_div`.

This is the identity that makes proper pushforward of cycles compatible with rational equivalence
along morphisms that contract the supporting subvarieties.

## References

* W. Fulton, _Intersection Theory_, 2nd ed. (1998), Proposition 1.4(a).
* The Stacks Project, Section 42.20, [Tag 02S0](https://stacks.math.columbia.edu/tag/02S0).
-/

public section

open AlgebraicGeometry CategoryTheory Order

universe u

namespace AlgebraicGeometry.Scheme.Hom

open TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.AlgebraicCycle (div)

variable {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]

variable (k : Type u) [Field k] [Y.Over (Spec (.of k))] [LocallyOfFiniteType (Y ↘ Spec (.of k))]

/-- *The pushforward of a principal cycle at the generic point.* Let $`f : X \longrightarrow Y` be a
quasi-compact dominant morphism locally of finite type of integral schemes, with {lean}`Y` locally
of finite type over a field. The coefficient at the generic point $`\eta` of {lean}`Y` of the
pushforward of $`\operatorname{div}(r)` with residue-degree weights is the degree over
$`\kappa(\eta)` of the principal cycle of {lean}`r` on the fibre $`X_{\eta}`. -/
theorem map_height_div_apply_genericPoint (f : X ⟶ Y) [QuasiCompact f] [LocallyOfFiniteType f]
    [IsDominant f] (r : X.functionFieldˣ) :
    haveI := LocallyOfFiniteType.isLocallyNoetherian (f ≫ Y ↘ Spec (.of k))
    haveI := LocallyOfFiniteType.isLocallyNoetherian (f.fiberToSpecResidueField (genericPoint Y))
    _root_.AlgebraicGeometry.AlgebraicCycle.map f height height (div r) (genericPoint Y) =
      _root_.AlgebraicGeometry.AlgebraicCycle.degree (f.fiberToSpecResidueField (genericPoint Y))
        (div (Units.map (f.fiberι (genericPoint Y)).functionFieldMap.hom.toMonoidHom r)) := by
  have := LocallyOfFiniteType.isLocallyNoetherian (f ≫ Y ↘ Spec (.of k))
  have := LocallyOfFiniteType.isLocallyNoetherian (f.fiberToSpecResidueField (genericPoint Y))
  refine induced_over (Spec (.of k)) f fun {_ _ _} ↦ ?_
  rw [_root_.AlgebraicGeometry.AlgebraicCycle.map_height_apply k,
    _root_.AlgebraicGeometry.AlgebraicCycle.degree_apply,
    ← finsum_set_coe_eq_finsum_mem, ← finsum_comp_equiv (f.fiberHomeo (genericPoint Y)).toEquiv]
  refine finsum_congr fun x ↦ ?_
  -- On the fibre, the residue degrees over `κ(η)` and the orders of `r` are those of `f` and `X`.
  have hdeg : (f.fiberToSpecResidueField (genericPoint Y)).residueDegree x =
      f.residueDegree (f.fiberι (genericPoint Y) x) :=
    residueDegree_eq_of_comp_eq (f.fiber_fac (genericPoint Y)).symm x
  simp only [Homeomorph.coe_toEquiv, fiberHomeo_apply, AlgebraicCycle.div_apply, Units.coe_map,
    RingHom.coe_toMonoidHom, nsmul_eq_mul]
  rw [ord_functionFieldMap_of_isIso_stalkMap, hdeg, mul_comm]

/-- Away from the case of a relative curve, the coefficient at a point {lean}`y` of the pushforward
of a principal cycle along a morphism to a scheme of smaller dimension vanishes: a point $`x` over
{lean}`y` contributing to it has codimension one and the dimension of {lean}`y`, which forces
{lean}`y` to be the generic point of {lean}`Y` and $`\dim X = \dim Y + 1`. -/
private lemma map_height_div_apply_eq_zero (f : X ⟶ Y) [QuasiCompact f] [LocallyOfFiniteType f]
    (hdim : topologicalKrullDim Y < topologicalKrullDim X) (r : X.functionFieldˣ) {y : Y}
    (hy : ¬(y = genericPoint Y ∧ topologicalKrullDim X = topologicalKrullDim Y + 1)) :
    haveI := LocallyOfFiniteType.isLocallyNoetherian (f ≫ Y ↘ Spec (.of k))
    _root_.AlgebraicGeometry.AlgebraicCycle.map f height height (div r) y = 0 := by
  have := LocallyOfFiniteType.isLocallyNoetherian (f ≫ Y ↘ Spec (.of k))
  refine induced_over (Spec (.of k)) f fun {_ _ _} ↦ ?_
  -- `X` and `Y` have finite dimensions `m` and `n`, the heights of their generic points.
  have hY := topologicalKrullDim_eq_toNat_height_genericPoint k (X := Y)
  have hX := topologicalKrullDim_eq_toNat_height_genericPoint k (X := X)
  rw [hY, hX] at hdim hy
  have hnm := (WithBot.coe_lt_coe.mp hdim)
  norm_cast at hnm hy
  rw [_root_.AlgebraicGeometry.AlgebraicCycle.map_height_apply k]
  refine finsum_mem_eq_zero_of_forall_eq_zero fun x (hx : f x = y) ↦ ?_
  by_contra h
  have hx1 : coheight x = 1 := by
    by_contra hx1
    exact h (by rw [AlgebraicCycle.div_apply, Scheme.ord_eq_zero_of_coheight_neq_one hx1,
      zero_mul])
  have hxy : height y = height x := by
    rw [← hx]
    exact height_apply_eq_height_of_residueDegree_ne_zero k f
      (by exact_mod_cast right_ne_zero_of_mul h)
  obtain ⟨c, d, hc, hd, hcd⟩ := exists_coheight_height k hX x
  obtain ⟨c', d', hc', hd', hcd'⟩ := exists_coheight_height k hY y
  obtain rfl : c = 1 := by exact_mod_cast hc.symm.trans hx1
  obtain rfl : d' = d := by exact_mod_cast hd'.symm.trans (hxy.trans hd)
  obtain rfl : c' = 0 := by omega
  refine hy ⟨?_, by omega⟩
  rw [← TauCeti.AlgebraicGeometry.Scheme.isMax_iff_eq_genericPoint, ← coheight_eq_zero, hc',
    Nat.cast_zero]

/-- *Pushforward of a principal cycle along a morphism with positive-dimensional fibres* (Fulton,
_Intersection Theory_, Proposition 1.4(a)). Let $`f : X \longrightarrow Y` be a proper dominant
morphism of integral schemes, with {lean}`Y` locally of finite type over a field and of smaller
dimension than {lean}`X`. For a nonzero rational function {lean}`r` on {lean}`X`, the pushforward of
$`\operatorname{div}(r)` with residue-degree weights vanishes. -/
theorem map_height_div_eq_zero (f : X ⟶ Y) [IsProper f] [IsDominant f]
    (hdim : topologicalKrullDim Y < topologicalKrullDim X) (r : X.functionFieldˣ) :
    haveI := LocallyOfFiniteType.isLocallyNoetherian (f ≫ Y ↘ Spec (.of k))
    _root_.AlgebraicGeometry.AlgebraicCycle.map f height height (div r) = 0 := by
  ext y
  by_cases hy : y = genericPoint Y ∧ topologicalKrullDim X = topologicalKrullDim Y + 1
  · -- The fibre over the generic point `η` is a proper integral curve over `κ(η)`, on which
    -- principal cycles have degree zero.
    obtain ⟨rfl, hm⟩ := hy
    let K : Type u := Y.residueField (genericPoint Y)
    let F := f.fiber (genericPoint Y)
    let _ : F.Over (Spec (.of K)) := ⟨f.fiberToSpecResidueField (genericPoint Y)⟩
    have : IsProper (F ↘ Spec (.of K)) :=
      inferInstanceAs (IsProper (f.fiberToSpecResidueField (genericPoint Y)))
    -- Both `Y` and the fibre have finite dimension, so `dim X = dim Y + 1` gives `dim F = 1`.
    have hF1 : topologicalKrullDim F = 1 := by
      have h := topologicalKrullDim_eq_add_topologicalKrullDim_fiber_genericPoint k f
      rw [hm, topologicalKrullDim_eq_toNat_height_genericPoint k (X := Y),
        topologicalKrullDim_eq_toNat_height_genericPoint K (X := F)] at h
      rw [topologicalKrullDim_eq_toNat_height_genericPoint K (X := F)]
      norm_cast at h ⊢
      omega
    have : F.IsCurveOver K := ⟨hF1⟩
    rw [map_height_div_apply_genericPoint k f r]
    exact _root_.TauCeti.AlgebraicGeometry.AlgebraicCycle.degree_div K _
  · exact map_height_div_apply_eq_zero k f hdim r hy

end AlgebraicGeometry.Scheme.Hom
