/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.IdealSheaf.EulerCharacteristic
public import TauCeti.AlgebraicGeometry.IdealSheaf.Rank
public import TauCeti.AlgebraicGeometry.Curves.Degree.Basic
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Finite
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Invertible
import TauCeti.AlgebraicGeometry.Curves.Smooth
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Regular
import scripts.DocRoles

set_option doc.verso true

/-!
# The Euler-characteristic degree of an effective Cartier divisor

Let $`X` be a scheme over a field $`k` and $`I \subseteq \mathcal{O}_X` an ideal sheaf whose closed
subscheme $`D = V(I)` is finite over $`k`, of rank $`\dim_k \Gamma(D, \mathcal{O}_D)`. The exact
sequence $`0 \to I \to \mathcal{O}_X \to \iota_* \mathcal{O}_D \to 0` and the vanishing of higher
cohomology on the affine Noetherian scheme $`D` give

  $`\chi(I) = \chi(\mathcal{O}_X) - \dim_k \Gamma(D, \mathcal{O}_D)`

({name (full := AlgebraicGeometry.Scheme.IdealSheafData.eulerCharBelow_sheaf)}`Scheme.IdealSheafData.eulerCharBelow_sheaf`,
in {module}`TauCeti.AlgebraicGeometry.IdealSheaf.EulerCharacteristic`), where $`\chi` is the
degree-$`2` truncation $`\dim H^0 - \dim H^1` and $`H^0(X, \mathcal{O}_X)`, $`H^1(X, \mathcal{O}_X)`
are assumed finite-dimensional. When $`I` is the ideal sheaf $`\mathcal{O}_X(-D)` of an effective
Cartier divisor $`D`, this says that the line bundle $`\mathcal{O}_X(-D)` has Euler-characteristic
degree $`-\dim_k \Gamma(D, \mathcal{O}_D)`
({forward (full := AlgebraicGeometry.Scheme.IdealSheafData.IsEffectiveCartier.eulerDegree_toInvertibleSheaf)}`Scheme.IdealSheafData.IsEffectiveCartier.eulerDegree_toInvertibleSheaf`).

Twisting the exact sequence by a line bundle $`L` with finite-dimensional $`H^0` and $`H^1` gives
$`\chi(L \otimes I) = \chi(L) - \dim_k \Gamma(D, \mathcal{O}_D)` (the rank-one case of
{name (full := AlgebraicGeometry.Scheme.IdealSheafData.eulerCharBelow_tensor_sheaf)}`Scheme.IdealSheafData.eulerCharBelow_tensor_sheaf`),
so twisting by $`\mathcal{O}_X(-D)` and by $`\mathcal{O}_X(D)` is additive on degrees
({forward (full := AlgebraicGeometry.Scheme.IdealSheafData.IsEffectiveCartier.eulerDegree_mk_mul_mk_toInvertibleSheaf)}`Scheme.IdealSheafData.IsEffectiveCartier.eulerDegree_mk_mul_mk_toInvertibleSheaf`
and
{forward (full := AlgebraicGeometry.Scheme.IdealSheafData.IsEffectiveCartier.eulerDegree_mk_mul_inv_mk_toInvertibleSheaf)}`Scheme.IdealSheafData.IsEffectiveCartier.eulerDegree_mk_mul_inv_mk_toInvertibleSheaf`),
without any integrality or regularity of $`X`. In particular $`\mathcal{O}_X(D)` has degree
$`\dim_k \Gamma(D, \mathcal{O}_D)`
({forward (full := AlgebraicGeometry.Scheme.IdealSheafData.IsEffectiveCartier.eulerDegree_inv_mk_toInvertibleSheaf)}`Scheme.IdealSheafData.IsEffectiveCartier.eulerDegree_inv_mk_toInvertibleSheaf`);
on a connected smooth proper curve over $`k` the finiteness hypotheses hold automatically
({forward (full := AlgebraicGeometry.Scheme.IdealSheafData.IsEffectiveCartier.eulerDegree_inv_mk_toInvertibleSheaf_of_smooth)}`Scheme.IdealSheafData.IsEffectiveCartier.eulerDegree_inv_mk_toInvertibleSheaf_of_smooth`).
This is the classical $`\deg \mathcal{O}_X(D) = \deg D` for effective divisors, with the degree of
$`D` read off as the rank of its closed subscheme, the notion of degree used for relative effective
Cartier divisors in families.

For a divisor mapping isomorphically to $`\operatorname{Spec} k`, such as a $`k`-rational point, the
degrees of $`\mathcal{O}_X(-D)` and $`\mathcal{O}_X(D)` are $`-1` and $`1`
({forward (full := AlgebraicGeometry.Scheme.IdealSheafData.IsEffectiveCartier.eulerDegree_toInvertibleSheaf_eq_neg_one_of_isIso)}`Scheme.IdealSheafData.IsEffectiveCartier.eulerDegree_toInvertibleSheaf_eq_neg_one_of_isIso`
and
{forward (full := AlgebraicGeometry.Scheme.IdealSheafData.IsEffectiveCartier.eulerDegree_inv_mk_toInvertibleSheaf_eq_one_of_isIso)}`Scheme.IdealSheafData.IsEffectiveCartier.eulerDegree_inv_mk_toInvertibleSheaf_eq_one_of_isIso`).

The rank is Mathlib's {name (full := AlgebraicGeometry.Scheme.Hom.finrank)}`Scheme.Hom.finrank` of
the finite morphism $`D \longrightarrow \operatorname{Spec} k`, evaluated at the unique point of
$`\operatorname{Spec} k`; it is $`\dim_k \Gamma(D, \mathcal{O}_D)` by
{name}`AlgebraicGeometry.Scheme.Hom.finrank_eq_finrank_of_field`.

The local-multiplicity version
{forward (full := AlgebraicGeometry.Scheme.IdealSheafData.IsEffectiveCartier.eulerDegree_inv_mk_toInvertibleSheaf_eq_finsum)}`Scheme.IdealSheafData.IsEffectiveCartier.eulerDegree_inv_mk_toInvertibleSheaf_eq_finsum`
expresses this degree as $`\Sigma_x [\kappa(x) : k] \cdot \mathcal{l}(\mathcal{O}_{X,x} / I_x)`,
summing over $`X` with zero contribution outside $`D`.

## References

* R. Hartshorne, _Algebraic Geometry_: Proposition II.6.18 ($`\mathcal{O}_X(-D)` is the ideal sheaf
  of $`D`), Lemma III.2.10 and Theorem III.3.5 (the cohomology of $`\mathcal{O}_D`), and the proof
  of Theorem IV.1.3 (Riemann–Roch), where degrees are computed from the same kind of exact sequence.
* [The Stacks Project, Section 33.44](https://stacks.math.columbia.edu/tag/0AYQ): degrees on
  proper curves, and the change of Euler characteristic under twisting by an effective Cartier
  divisor.
-/

public section

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry Order
open TauCeti.AlgebraicGeometry Scheme.Modules

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

noncomputable section

variable (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))] (I : X.IdealSheafData)

section Finite

variable [IsFinite (I.subschemeι ≫ X ↘ Spec (.of k))]

section FiniteCohomology

variable [FiniteDimensional k (Cohomology (InvertibleSheaf.trivial X).obj 0)]
  [FiniteDimensional k (Cohomology (InvertibleSheaf.trivial X).obj 1)]

/-- *The degree of $`\mathcal{O}_X(-D)`.* On a scheme over a field {lean}`k` with finite-dimensional
$`H^0(X, \mathcal{O}_X)` and $`H^1(X, \mathcal{O}_X)`, the ideal sheaf $`\mathcal{O}_X(-D)` of an
effective Cartier divisor $`D` finite over {lean}`k` has Euler-characteristic degree
$`-\dim_k \Gamma(D, \mathcal{O}_D)`, the negative of the rank of
$`D \longrightarrow \operatorname{Spec} k`. -/
theorem IsEffectiveCartier.eulerDegree_toInvertibleSheaf (hI : I.IsEffectiveCartier)
    (s : Spec (.of k)) :
    hI.toInvertibleSheaf.eulerDegree k = -((I.subschemeι ≫ X ↘ Spec (.of k)).finrank s : ℤ) := by
  rw [InvertibleSheaf.eulerDegree_def, IsEffectiveCartier.toInvertibleSheaf_obj,
    eulerCharBelow_sheaf k I s]
  ring

/-- *Twisting by $`\mathcal{O}_X(-D)` lowers the degree by $`\deg D`.* On a scheme over a field
{lean}`k` with finite-dimensional $`H^0(X, \mathcal{O}_X)` and $`H^1(X, \mathcal{O}_X)`, let $`D` be
an effective Cartier divisor finite over {lean}`k` and {lean}`L` a line bundle with
finite-dimensional $`H^0(X, L)` and $`H^1(X, L)`. Then
$`\deg (L \otimes \mathcal{O}_X(-D)) = \deg L + \deg \mathcal{O}_X(-D)`. No integrality or
regularity of {lean}`X` is needed. -/
theorem IsEffectiveCartier.eulerDegree_mk_mul_mk_toInvertibleSheaf (hI : I.IsEffectiveCartier)
    (L : InvertibleSheaf X) [FiniteDimensional k (Cohomology L.obj 0)]
    [FiniteDimensional k (Cohomology L.obj 1)] :
    LineBundleClass.eulerDegree k
        (LineBundleClass.mk L * LineBundleClass.mk hI.toInvertibleSheaf) =
      L.eulerDegree k + hI.toInvertibleSheaf.eulerDegree k := by
  -- `L` is a vector bundle of rank one.
  let E := (InvertibleSheaf.toFixedRankOne X).obj L
  have hE : E.obj.obj = L.obj := by
    rw [InvertibleSheaf.toFixedRankOne_obj_obj, ObjectProperty.ιOfLE_obj_obj]
  have : FiniteDimensional k (Cohomology E.obj.obj 0) := hE ▸ inferInstance
  have : FiniteDimensional k (Cohomology E.obj.obj 1) := hE ▸ inferInstance
  have h := eulerCharBelow_tensor_sheaf k I E default
  rw [hE, Nat.cast_one, one_mul] at h
  rw [hI.eulerDegree_toInvertibleSheaf k I default, ← LineBundleClass.mk_tensorProduct,
    LineBundleClass.eulerDegree_mk, InvertibleSheaf.eulerDegree_def,
    InvertibleSheaf.eulerDegree_def,
    eulerCharBelow_congr k (InvertibleSheaf.tensorProductObjIso _ _) 2,
    IsEffectiveCartier.toInvertibleSheaf_obj, h]
  ring

/-- *Twisting by $`\mathcal{O}_X(D)` raises the degree by $`\deg D`.* On a scheme over a field
{lean}`k` with finite-dimensional $`H^0(X, \mathcal{O}_X)` and $`H^1(X, \mathcal{O}_X)`, let $`D` be
an effective Cartier divisor finite over {lean}`k` and {lean}`L` a line bundle with
finite-dimensional $`H^0(X, L)` and $`H^1(X, L)`. Then
$`\deg (L \otimes \mathcal{O}_X(D)) = \deg L - \deg \mathcal{O}_X(-D)`, the class of
$`\mathcal{O}_X(D)` being the inverse of that of $`\mathcal{O}_X(-D)`. -/
theorem IsEffectiveCartier.eulerDegree_mk_mul_inv_mk_toInvertibleSheaf
    (hI : I.IsEffectiveCartier) (L : InvertibleSheaf X) [FiniteDimensional k (Cohomology L.obj 0)]
    [FiniteDimensional k (Cohomology L.obj 1)] :
    LineBundleClass.eulerDegree k
        (LineBundleClass.mk L * (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹) =
      L.eulerDegree k - hI.toInvertibleSheaf.eulerDegree k := by
  obtain ⟨M, hM⟩ := LineBundleClass.mk_surjective
    (LineBundleClass.mk L * (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹)
  -- `M ⊗ 𝒪_X(-D)` is isomorphic to `L`, so `M` has finite-dimensional `H⁰` and `H¹` too.
  have hML : LineBundleClass.mk M * LineBundleClass.mk hI.toInvertibleSheaf =
      LineBundleClass.mk L := by
    rw [hM, inv_mul_cancel_right]
  obtain ⟨e⟩ := LineBundleClass.mk_eq_mk_iff.mp
    ((LineBundleClass.mk_tensorProduct M hI.toInvertibleSheaf).trans hML)
  let e' : M.obj ⊗ I.sheaf ≅ L.obj :=
    eqToIso (by rw [IsEffectiveCartier.toInvertibleSheaf_obj]) ≪≫
      (InvertibleSheaf.tensorProductObjIso M hI.toInvertibleSheaf).symm ≪≫ e
  have hiff := I.finiteDimensional_cohomology_tensor_sheaf_iff (k := k)
    (E := (InvertibleSheaf.toFixedRankOne X).obj M)
  rw [InvertibleSheaf.toFixedRankOne_obj_obj, ObjectProperty.ιOfLE_obj_obj] at hiff
  have hfin := hiff.mp fun i hi ↦
    (finiteDimensional_cohomology_congr k e' i).mpr (by interval_cases i <;> infer_instance)
  have := hfin 0 (by omega)
  have := hfin 1 (by omega)
  have h := hI.eulerDegree_mk_mul_mk_toInvertibleSheaf k I M
  rw [hML, LineBundleClass.eulerDegree_mk] at h
  rw [← hM, LineBundleClass.eulerDegree_mk, h, add_sub_cancel_right]

/-- *The degree of $`\mathcal{O}_X(D)`.* On a scheme over a field {lean}`k` with finite-dimensional
$`H^0(X, \mathcal{O}_X)` and $`H^1(X, \mathcal{O}_X)`, as for a proper curve, the line bundle
$`\mathcal{O}_X(D)` of an effective Cartier divisor $`D` finite over {lean}`k` has
Euler-characteristic degree $`\dim_k \Gamma(D, \mathcal{O}_D)`, the rank of the finite morphism
$`D \longrightarrow \operatorname{Spec} k`. No integrality or regularity of {lean}`X` is needed. -/
theorem IsEffectiveCartier.eulerDegree_inv_mk_toInvertibleSheaf (hI : I.IsEffectiveCartier)
    (s : Spec (.of k)) :
    LineBundleClass.eulerDegree k (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹ =
      (I.subschemeι ≫ X ↘ Spec (.of k)).finrank s := by
  have h := hI.eulerDegree_mk_mul_inv_mk_toInvertibleSheaf k I (InvertibleSheaf.trivial X)
  rw [LineBundleClass.mk_trivial, one_mul, InvertibleSheaf.eulerDegree_trivial,
    hI.eulerDegree_toInvertibleSheaf k I s, zero_sub, neg_neg] at h
  exact h

/-- The Euler-characteristic degree of $`\mathcal{O}_X(D)` for an effective Cartier divisor finite
over {lean}`k` is the sum over {lean}`X` of the local quotient lengths weighted by residue degrees.
Only points of $`D` contribute; finite-dimensional $`H^0` and $`H^1` of $`\mathcal{O}_X` suffice. -/
theorem IsEffectiveCartier.eulerDegree_inv_mk_toInvertibleSheaf_eq_finsum
    (hI : I.IsEffectiveCartier) :
    LineBundleClass.eulerDegree k (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹ = ∑ᶠ x : X,
      ((X ↘ Spec (.of k)).residueDegree x : ℤ) *
        (Module.length (X.presheaf.stalk x) (X.presheaf.stalk x ⧸ I.stalkIdeal x)).toNat := by
  rw [hI.eulerDegree_inv_mk_toInvertibleSheaf k I default,
    Scheme.Hom.finrank_comp_eq_finsum_of_isClosedImmersion, ker_subschemeι]
  exact (Nat.castAddMonoidHom ℤ).map_finsum_of_injective Nat.cast_injective _ |>.trans
    (finsum_congr fun x ↦ Nat.cast_mul _ _)

end FiniteCohomology

end Finite

section RationalPoint

variable [IsIso (I.subschemeι ≫ X ↘ Spec (.of k))]
  [FiniteDimensional k (Cohomology (InvertibleSheaf.trivial X).obj 0)]
  [FiniteDimensional k (Cohomology (InvertibleSheaf.trivial X).obj 1)]

/-- *The degree of $`\mathcal{O}_X(-P)` for a rational point.* On a scheme over a field {lean}`k`
with finite-dimensional $`H^0(X, \mathcal{O}_X)` and $`H^1(X, \mathcal{O}_X)`, if the effective
Cartier divisor $`D` maps isomorphically to $`\operatorname{Spec} k`, as a {lean}`k`-rational point
does, then $`\mathcal{O}_X(-D)` has degree $`-1`. -/
theorem IsEffectiveCartier.eulerDegree_toInvertibleSheaf_eq_neg_one_of_isIso
    (hI : I.IsEffectiveCartier) : hI.toInvertibleSheaf.eulerDegree k = -1 := by
  rw [hI.eulerDegree_toInvertibleSheaf k I default, Scheme.Hom.finrank_eq_one_of_isIso,
    Pi.one_apply, Nat.cast_one]

/-- *The degree of $`\mathcal{O}_X(P)` for a rational point.* On a scheme over a field {lean}`k`
with finite-dimensional $`H^0(X, \mathcal{O}_X)` and $`H^1(X, \mathcal{O}_X)`, if the effective
Cartier divisor $`D` maps isomorphically to $`\operatorname{Spec} k`, as a {lean}`k`-rational point
does, then $`\mathcal{O}_X(D)` has degree $`1`. -/
theorem IsEffectiveCartier.eulerDegree_inv_mk_toInvertibleSheaf_eq_one_of_isIso
    (hI : I.IsEffectiveCartier) :
    LineBundleClass.eulerDegree k (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹ = 1 := by
  rw [hI.eulerDegree_inv_mk_toInvertibleSheaf k I default, Scheme.Hom.finrank_eq_one_of_isIso,
    Pi.one_apply, Nat.cast_one]

end RationalPoint

section Smooth

variable [IsProper (X ↘ Spec (.of k))] [SmoothOfRelativeDimension 1 (X ↘ Spec (.of k))]
  [ConnectedSpace X]

/-- *The degree of $`\mathcal{O}_X(D)` on a smooth curve.* On a connected smooth proper curve over a
field {lean}`k`, the line bundle $`\mathcal{O}_X(D)` of an effective Cartier divisor $`D` has
Euler-characteristic degree $`\dim_k \Gamma(D, \mathcal{O}_D)`, the rank of the finite morphism
$`D \longrightarrow \operatorname{Spec} k`. The geometric hypotheses supply integrality, discrete
valuation rings in codimension one and the finiteness of $`H^1(X, \mathcal{O}_X)`; no rational point
or perfect-field assumption is needed. -/
theorem IsEffectiveCartier.eulerDegree_inv_mk_toInvertibleSheaf_of_smooth
    (hI : I.IsEffectiveCartier) (s : Spec (.of k)) :
    LineBundleClass.eulerDegree k (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹ =
      (I.subschemeι ≫ X ↘ Spec (.of k)).finrank s := by
  have := SmoothOfRelativeDimension.smooth 1 (X ↘ Spec (.of k))
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of k))
  have hcurve := Scheme.IsCurveOver.of_smooth_of_connected k X
  have := isDiscreteValuationRing_stalk_of_smooth k (X := X)
  have hdim := hcurve.topologicalKrullDim_eq_one
  have := finiteDimensional_cohomology_one_trivial_of_isProper k hdim
  have : RelativeDimensionLE 1 (X ↘ Spec (.of k)) :=
    (relativeDimensionLE_iff_of_field _).mpr (by exact_mod_cast hdim.le)
  -- Over a field every effective Cartier divisor is relative, hence finite over `k`.
  have : IsFinite (I.subschemeι ≫ X ↘ Spec (.of k)) := hI.isFinite_subschemeι_comp
  have := InvertibleSheaf.finiteDimensional_cohomology_zero k
    (coheight_le_of_relativeDimensionLE_of_field (d := 1) (X ↘ Spec (.of k)))
    (InvertibleSheaf.trivial X)
  exact hI.eulerDegree_inv_mk_toInvertibleSheaf k I s

end Smooth

end

end AlgebraicGeometry.Scheme.IdealSheafData
