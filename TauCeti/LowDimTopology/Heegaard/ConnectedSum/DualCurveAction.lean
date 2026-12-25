/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Heegaard.ConnectedSum.Exterior
public import TauCeti.LowDimTopology.Heegaard.HomologyAction
import TauCeti.LinearAlgebra.ExteriorAlgebra.Contraction
import scripts.DocRoles

set_option doc.verso true

/-!
# The action of curves on $`\widehat{HF}(\#^k (S^1 \times S^2))`

The connected sum of a pointed Heegaard diagram with the genus-one diagram of $`S^1 \times S^2`
({name}`TauCeti.HeegaardRegionSystem.sumCircleTimesSphere`) adds an $`\alpha`-circle and a
$`\beta`-circle meeting in two points $`p = 0` and $`q = 1`, which bound the two bigons $`B_1` and
$`B_2`. A curve dual to the new $`\alpha`-circle crosses it once, so it pairs with one of the two
bigons and not with the other. This file computes the action of curves
({name}`TauCeti.HeegaardRegionSystem.hatCurveAction`) on the hat complex of the connected sum, and
deduces that on $`\widehat{HF}(\#^k (S^1 \times S^2))` the dual curves of the $`k` new
$`\alpha`-circles act by exterior multiplication.

* *One connected sum.* Let $`\zeta` be a weight on the $`\alpha`-arcs of the connected sum in a
  region $`r_0` containing a basepoint, so that
  $`\zeta(\mathrm{inr}\,0) + \zeta(\mathrm{inr}\,1)` is, modulo two, the number of times the
  curve crosses the new $`\alpha`-circle. Between generators with the same new point the counted
  domains are the old ones, and they pair with the curve as in the old diagram
  ({forward}`TauCeti.HeegaardRegionSystem.hatCurveCoefficient_sumCircleTimesSphere_self`). From $`p`
  to $`q` they are the old domains of Maslov index zero together with one of the two bigons; the old
  domain pairs with the curve in the same way for both bigons, so only the pairings
  $`\zeta(\mathrm{inr}\,0)` of $`B_1` and $`\zeta(\mathrm{inr}\,1)` of $`B_2` survive modulo two
  ({forward}`TauCeti.HeegaardRegionSystem.hatCurveCoefficient_sumCircleTimesSphere_zero_one`). In a
  nice weakly admissible diagram the zero domain is the only old domain of Maslov index zero, so
  under the identification $`\widehat{CF}(Y) \otimes W \cong \widehat{CF}(Y \# (S^1 \times S^2))`
  the action is
  $`A_{\zeta|Y} \otimes 1 + (\zeta(\mathrm{inr}\,0) + \zeta(\mathrm{inr}\,1)) \cdot (1 \otimes \sigma)`,
  where $`\sigma` sends $`p` to $`q` and $`q` to zero
  ({forward (full := TauCeti.HeegaardRegionSystem.IsNice.hatCurveAction_sumCircleTimesSphere_comp_addBasepointChainEquiv)}`IsNice.hatCurveAction_sumCircleTimesSphere_comp_addBasepointChainEquiv`
  in the namespace {name}`TauCeti.HeegaardRegionSystem`). Unlike the hat differential, in which the
  two bigons cancel, the action can tell them apart.
* *$`k` connected sums.* For $`v \colon \operatorname{Fin}(k) \to \operatorname{ZMod}(2)`, let
  $`\gamma_v` cross the $`\alpha`-arc from $`p` of the $`i`-th new $`\alpha`-circle $`v(i)` times
  and no other $`\alpha`-arc
  ({forward}`TauCeti.HeegaardRegionSystem.iterateSumCircleTimesSphereDualWeight`): the sum of
  $`v(i)` copies of a curve dual to the $`i`-th new $`\alpha`-circle. In the $`k`-fold connected sum
  of a nice weakly admissible diagram, $`\gamma_v` sends the generator $`(x, \varepsilon)` to the
  sum, over the $`i` at which $`\varepsilon` chooses $`p`, of $`v(i)` times the generator obtained
  by moving to $`q` on the $`i`-th new curve
  ({forward}`TauCeti.HeegaardRegionSystem.IsNice.hatCurveAction_iterateSumCircleTimesSphere_single`).
* *Exterior multiplication on $`\widehat{HF}(\#^k (S^1 \times S^2))`.* For the diagram of
  $`\#^k (S^1 \times S^2)` obtained from the genus-one diagram of $`S^3` the hat differential
  vanishes, so each $`A_{\gamma_v}` induces a map on homology. Under the identification
  $`\widehat{HF}(\#^k (S^1 \times S^2)) \cong \Lambda^* \mathbb{F}_2^k` of
  {name}`TauCeti.HeegaardRegionSystem.hatHomologyIterateSumCircleTimesSphereLensSpaceEquiv`, which
  sends the class of the generator choosing $`q` on the curves of $`s` to $`e_s`, it is left
  multiplication by $`v`
  ({forward (full := TauCeti.HeegaardRegionSystem.hatHomologyIterateSumCircleTimesSphereLensSpaceEquiv_homologyMap_hatCurveAction)}`hatHomologyIterateSumCircleTimesSphereLensSpaceEquiv_homologyMap_hatCurveAction`).
  So the maps square to zero and commute with each other
  ({forward (full := TauCeti.HeegaardRegionSystem.homologyMap_hatCurveAction_iterateSumCircleTimesSphere_lensSpace_comp_self)}`homologyMap_hatCurveAction_iterateSumCircleTimesSphere_lensSpace_comp_self`,
  {forward (full := TauCeti.HeegaardRegionSystem.homologyMap_hatCurveAction_iterateSumCircleTimesSphere_lensSpace_comm)}`homologyMap_hatCurveAction_iterateSumCircleTimesSphere_lensSpace_comm`).
* *The module structure.* The maps induced by the curves $`\gamma_v` are linear in $`v`
  ({forward}`TauCeti.HeegaardRegionSystem.hatHomologyIterateSumCircleTimesSphereLensSpaceCurveAction`),
  and as they square to zero they extend to an action of $`\Lambda^* \mathbb{F}_2^k`
  ({forward}`TauCeti.HeegaardRegionSystem.hatHomologyIterateSumCircleTimesSphereLensSpaceExteriorAction`),
  for which the identification $`\widehat{HF}(\#^k (S^1 \times S^2)) \cong \Lambda^* \mathbb{F}_2^k`
  is linear
  ({forward (full := TauCeti.HeegaardRegionSystem.hatHomologyIterateSumCircleTimesSphereLensSpaceEquiv_exteriorAction)}`hatHomologyIterateSumCircleTimesSphereLensSpaceEquiv_exteriorAction`).
  So $`\widehat{HF}(\#^k (S^1 \times S^2))` is a free module of rank one over
  $`\Lambda^* \mathbb{F}_2^k`, generated by the class $`1 = e_\emptyset` of the top generator. For
  every Maslov grading each dual curve lowers the degree by one
  ({forward (full := TauCeti.HeegaardRegionSystem.IsMaslovGrading.homologyMap_hatCurveAction_iterateSumCircleTimesSphere_lensSpace_mem_piece)}`IsMaslovGrading.homologyMap_hatCurveAction_iterateSumCircleTimesSphere_lensSpace_mem_piece`);
  that the degree shift of a class below the top generator is its exterior degree is
  {name (full := TauCeti.HeegaardRegionSystem.IsMaslovGrading.mem_hatHomologyGrading_piece_iterateSumCircleTimesSphere_lensSpace_iff)}`IsMaslovGrading.mem_hatHomologyGrading_piece_iterateSumCircleTimesSphere_lensSpace_iff`.

Identifying $`v` with the class $`\sum_i v(i) [\gamma_i]` of
$`H_1(\#^k (S^1 \times S^2); \mathbb{F}_2) \cong \mathbb{F}_2^k`, and these counts with those of
holomorphic disks, are not formalized here.

## Main definitions

* {forward}`TauCeti.HeegaardRegionSystem.iterateSumCircleTimesSphereDualWeight`: the weight of a sum
  of curves dual to the new $`\alpha`-circles of the $`k`-fold connected sum.
* {forward}`TauCeti.HeegaardRegionSystem.hatHomologyIterateSumCircleTimesSphereLensSpaceExteriorAction`:
  the action of $`\Lambda^* \mathbb{F}_2^k` on $`\widehat{HF}(\#^k (S^1 \times S^2))` generated by
  the dual curves.

## Main results

* {forward (full := TauCeti.HeegaardRegionSystem.IsNice.hatCurveAction_sumCircleTimesSphere_comp_addBasepointChainEquiv)}`IsNice.hatCurveAction_sumCircleTimesSphere_comp_addBasepointChainEquiv`:
  the action of a curve on the hat complex of $`Y \# (S^1 \times S^2)`.
* {forward}`TauCeti.HeegaardRegionSystem.IsNice.hatCurveAction_iterateSumCircleTimesSphere_single`:
  the action of the dual curves on the generators of the $`k`-fold connected sum.
* {forward (full := TauCeti.HeegaardRegionSystem.hatHomologyIterateSumCircleTimesSphereLensSpaceEquiv_homologyMap_hatCurveAction)}`hatHomologyIterateSumCircleTimesSphereLensSpaceEquiv_homologyMap_hatCurveAction`:
  on $`\widehat{HF}(\#^k (S^1 \times S^2)) \cong \Lambda^* \mathbb{F}_2^k` the dual curves act by
  exterior multiplication.
* {forward (full := TauCeti.HeegaardRegionSystem.IsMaslovGrading.homologyMap_hatCurveAction_iterateSumCircleTimesSphere_lensSpace_mem_piece)}`IsMaslovGrading.homologyMap_hatCurveAction_iterateSumCircleTimesSphere_lensSpace_mem_piece`:
  the dual curves lower the degree of $`\widehat{HF}(\#^k (S^1 \times S^2))` by one.
* {forward (full := TauCeti.HeegaardRegionSystem.hatHomologyIterateSumCircleTimesSphereLensSpaceEquiv_exteriorAction)}`hatHomologyIterateSumCircleTimesSphereLensSpaceEquiv_exteriorAction`:
  the identification $`\widehat{HF}(\#^k (S^1 \times S^2)) \cong \Lambda^* \mathbb{F}_2^k` is linear
  over $`\Lambda^* \mathbb{F}_2^k`.

## References

* P. Ozsváth and Z. Szabó, *Holomorphic disks and topological invariants for closed
  three-manifolds*, Ann. of Math. *159* (2004),
  [arXiv:math/0101206](https://arxiv.org/abs/math/0101206), §4.2.5 (the action of $`H_1`).
* P. Ozsváth and Z. Szabó, *Absolutely graded Floer homologies and intersection forms for
  four-manifolds with boundary*, Adv. Math. *173* (2003),
  [arXiv:math/0110170](https://arxiv.org/abs/math/0110170), §9 ($`HF(\#^k (S^1 \times S^2))` as a
  module over $`\Lambda^* H_1`).
-/

public section

namespace TauCeti

namespace HeegaardRegionSystem

universe u v w

variable {n : ℕ} {Point : Type u} {Region : Type v} {Basepoint : Type w}
  (H : HeegaardRegionSystem n Point Region Basepoint)

open Function
open scoped TensorProduct

/-! ### One connected sum -/

section ConnectedSum

variable [Fintype Point] (r₀ : Region)

/-- The pairing of a curve with the $`\alpha`-boundary of a domain of the connected sum with
$`S^1 \times S^2`: its pairing with the old $`\alpha`-arcs, plus the multiplicity of $`B_1` minus
that of {lean}`r₀` on the new $`\alpha`-arc from $`p`, and the multiplicity of {lean}`r₀` minus that
of $`B_2` on the new $`\alpha`-arc from $`q`. -/
theorem alphaPairing_sumCircleTimesSphere (ζ : Point ⊕ Fin 2 → ZMod 2)
    (D : Region ⊕ Fin 2 → ℤ) :
    (H.sumCircleTimesSphere r₀).alphaPairing ζ D =
      H.alphaPairing (ζ ∘ Sum.inl) (D ∘ Sum.inl) +
        ζ (Sum.inr 0) * ((D (Sum.inr 0) - D (Sum.inl r₀) : ℤ) : ZMod 2) +
        ζ (Sum.inr 1) * ((D (Sum.inl r₀) - D (Sum.inr 1) : ℤ) : ZMod 2) := by
  simp [Fintype.sum_sum_type, Fin.sum_univ_two, add_assoc]

variable [DecidableEq Region] [Fintype Region] {χ : Region → ℤ}

/-- Between generators with the same new point, the action of a curve on the hat complex of the
connected sum with $`S^1 \times S^2` in a region containing a basepoint has the coefficients of the
action of its restriction to the old $`\alpha`-arcs on the original diagram. -/
theorem hatCurveCoefficient_sumCircleTimesSphere_self (hr₀ : r₀ ∈ Set.range H.basepoint)
    (ζ : Point ⊕ Fin 2 → ZMod 2) (x y : H.Generator) (i : Fin 2) :
    (H.sumCircleTimesSphere r₀).hatCurveCoefficient (sumCircleTimesSphereEuler χ r₀) ζ
        (H.addBasepointGenerator r₀ x i) (H.addBasepointGenerator r₀ y i) =
      H.hatCurveCoefficient χ (ζ ∘ Sum.inl) x y := by
  have hinj : Injective fun E : Region → ℤ => (Sum.elim E 0 : Region ⊕ Fin 2 → ℤ) :=
    fun E E' h => by simpa using congrArg (· ∘ Sum.inl) h
  rw [hatCurveCoefficient_def, H.hatDomains_sumCircleTimesSphere_self r₀ hr₀,
    finsum_mem_image hinj.injOn, hatCurveCoefficient_def]
  refine finsum_mem_congr rfl fun E hE => ?_
  obtain ⟨z₀, rfl⟩ := hr₀
  -- The old domain vanishes on `r₀`, which contains a basepoint, and on the two bigons.
  have hz : E (H.basepoint z₀) = 0 := (mem_hatDomains_iff.mp hE).2.1 z₀
  rw [alphaPairing_sumCircleTimesSphere]
  simp [hz]

/-- From the new point $`p` to the new point $`q`, the action of a curve on the hat complex of the
connected sum with $`S^1 \times S^2` in a region containing a basepoint counts, modulo two, the old
nonnegative domains of Maslov index zero avoiding the basepoints, each with the weight
{lean}`ζ (Sum.inr 0) + ζ (Sum.inr 1)` of the curve on the new $`\alpha`-circle: with the bigon
$`B_1` such a domain pairs with the curve to $`a + \zeta(\mathrm{inr}\,0)`, and with $`B_2` to
$`a - \zeta(\mathrm{inr}\,1)`, where $`a` is the pairing of the old domain. -/
theorem hatCurveCoefficient_sumCircleTimesSphere_zero_one (hr₀ : r₀ ∈ Set.range H.basepoint)
    (hW : H.WeaklyAdmissible) (ζ : Point ⊕ Fin 2 → ZMod 2) (x y : H.Generator) :
    (H.sumCircleTimesSphere r₀).hatCurveCoefficient (sumCircleTimesSphereEuler χ r₀) ζ
        (H.addBasepointGenerator r₀ x 0) (H.addBasepointGenerator r₀ y 1) =
      (ζ (Sum.inr 0) + ζ (Sum.inr 1)) *
        {E | H.IsDomainBetween x y E ∧ (∀ z, E (H.basepoint z) = 0) ∧ 0 ≤ E ∧
          H.maslovIndex χ x y E = 0}.ncard := by
  set Z := {E | H.IsDomainBetween x y E ∧ (∀ z, E (H.basepoint z) = 0) ∧ 0 ≤ E ∧
    H.maslovIndex χ x y E = 0}
  have hZ : Z.Finite :=
    (hW.weaklyAdmissibleAt χ y).finite_setOf_isDomainBetween_basepoint_eq_nonneg_index x 0 0
  have hinj : Injective fun c : (Region → ℤ) × Fin 2 =>
      (Sum.elim c.1 (Pi.single c.2 1) : Region ⊕ Fin 2 → ℤ) := by
    rintro ⟨E, k⟩ ⟨E', k'⟩ h
    have h₁ : E = E' := by simpa using congrArg (· ∘ Sum.inl) h
    have h₂ : (Pi.single k 1 : Fin 2 → ℤ) = Pi.single k' 1 := by
      simpa using congrArg (· ∘ Sum.inr) h
    have h₃ : k = k' := by
      by_contra hk
      simpa [Pi.single_apply, hk] using congrFun h₂ k
    rw [h₁, h₃]
  have hprod :
      (hZ.prod Set.finite_univ).toFinset = hZ.toFinset ×ˢ (Finset.univ : Finset (Fin 2)) := by
    ext
    simp
  rw [hatCurveCoefficient_def, H.hatDomains_sumCircleTimesSphere_zero_one r₀ hr₀,
    finsum_mem_image hinj.injOn, finsum_mem_eq_finite_toFinset_sum _ (hZ.prod Set.finite_univ),
    hprod, Finset.sum_product, Set.ncard_eq_toFinset_card Z hZ, mul_comm, ← nsmul_eq_mul,
    ← Finset.sum_const]
  refine Finset.sum_congr rfl fun E hE => ?_
  obtain ⟨z₀, rfl⟩ := hr₀
  -- The old domain vanishes on `r₀`, so only the bigon pairs with the new `α`-arcs.
  have hz : E (H.basepoint z₀) = 0 := ((Set.Finite.mem_toFinset hZ).mp hE).2.1 z₀
  simp only [Fin.sum_univ_two, alphaPairing_sumCircleTimesSphere]
  simp only [Sum.elim_comp_inl, Sum.elim_inr, Sum.elim_inl, hz, Pi.single_eq_same,
    Pi.single_apply, ite_false, one_ne_zero, zero_ne_one]
  generalize H.alphaPairing (ζ ∘ Sum.inl) E = a
  generalize ζ (Sum.inr 0) = b
  generalize ζ (Sum.inr 1) = c
  revert a b c
  decide

/-- No domain counted by the hat differential of the connected sum with $`S^1 \times S^2` in a
region containing a basepoint runs from $`q` to $`p`, so neither does the action of a curve. -/
theorem hatCurveCoefficient_sumCircleTimesSphere_one_zero (hr₀ : r₀ ∈ Set.range H.basepoint)
    (ζ : Point ⊕ Fin 2 → ZMod 2) (x y : H.Generator) :
    (H.sumCircleTimesSphere r₀).hatCurveCoefficient (sumCircleTimesSphereEuler χ r₀) ζ
        (H.addBasepointGenerator r₀ x 1) (H.addBasepointGenerator r₀ y 0) = 0 :=
  hatCurveCoefficient_eq_zero_of_hatDomains_eq_empty
    (H.hatDomains_sumCircleTimesSphere_one_zero r₀ hr₀ x y)

variable {H} in
/-- In a nice weakly admissible diagram, the action of a curve on the connected sum with
$`S^1 \times S^2` in a region containing a basepoint has coefficient from $`(x, p)` to $`(x, q)` the
weight {lean}`ζ (Sum.inr 0) + ζ (Sum.inr 1)` of the curve on the new $`\alpha`-circle: the counted
domains are the two bigons. -/
theorem IsNice.hatCurveCoefficient_sumCircleTimesSphere_zero_one_self (hN : H.IsNice χ)
    (hW : H.WeaklyAdmissible) (hr₀ : r₀ ∈ Set.range H.basepoint) (ζ : Point ⊕ Fin 2 → ZMod 2)
    (x : H.Generator) :
    (H.sumCircleTimesSphere r₀).hatCurveCoefficient (sumCircleTimesSphereEuler χ r₀) ζ
        (H.addBasepointGenerator r₀ x 0) (H.addBasepointGenerator r₀ x 1) =
      ζ (Sum.inr 0) + ζ (Sum.inr 1) := by
  rw [H.hatCurveCoefficient_sumCircleTimesSphere_zero_one r₀ hr₀ hW,
    hN.setOf_maslovIndex_eq_zero_self hW, Set.ncard_singleton, Nat.cast_one, mul_one]

variable {H} in
/-- In a nice weakly admissible diagram, the action of a curve on the connected sum with
$`S^1 \times S^2` in a region containing a basepoint does not run from $`(x, p)` to $`(y, q)` for
$`x \ne y`. -/
theorem IsNice.hatCurveCoefficient_sumCircleTimesSphere_zero_one_of_ne (hN : H.IsNice χ)
    (hW : H.WeaklyAdmissible) (hr₀ : r₀ ∈ Set.range H.basepoint) (ζ : Point ⊕ Fin 2 → ZMod 2)
    {x y : H.Generator} (hxy : x ≠ y) :
    (H.sumCircleTimesSphere r₀).hatCurveCoefficient (sumCircleTimesSphereEuler χ r₀) ζ
        (H.addBasepointGenerator r₀ x 0) (H.addBasepointGenerator r₀ y 1) = 0 := by
  rw [H.hatCurveCoefficient_sumCircleTimesSphere_zero_one r₀ hr₀ hW,
    hN.setOf_maslovIndex_eq_zero_of_ne hxy, Set.ncard_empty, Nat.cast_zero, mul_zero]

variable {H} in
/-- *The action of a curve on the hat complex of $`Y \# (S^1 \times S^2)`.* In a nice weakly
admissible diagram, the action of a curve on the hat complex of the connected sum with
$`S^1 \times S^2` in a region containing a basepoint is $`A \otimes 1 + c \cdot (1 \otimes \sigma)`
on $`\widehat{CF}(Y) \otimes W`, under the identification
{name}`TauCeti.HeegaardRegionSystem.addBasepointChainEquiv` sending $`x \otimes k` to the generator
$`(x, k)`. Here $`A` is the action of the restriction of the curve to the old $`\alpha`-arcs, $`c`
is its weight {lean}`ζ (Sum.inr 0) + ζ (Sum.inr 1)` on the new $`\alpha`-circle, and $`\sigma` sends
the new point $`p = 0` to $`q = 1` and $`q` to zero. -/
theorem IsNice.hatCurveAction_sumCircleTimesSphere_comp_addBasepointChainEquiv (hN : H.IsNice χ)
    (hW : H.WeaklyAdmissible) (hr₀ : r₀ ∈ Set.range H.basepoint) (ζ : Point ⊕ Fin 2 → ZMod 2) :
    (H.sumCircleTimesSphere r₀).hatCurveAction (sumCircleTimesSphereEuler χ r₀) ζ ∘ₗ
        (H.addBasepointChainEquiv r₀).toLinearMap =
      (H.addBasepointChainEquiv r₀).toLinearMap ∘ₗ
        (TensorProduct.map (H.hatCurveAction χ (ζ ∘ Sum.inl)) LinearMap.id +
          (ζ (Sum.inr 0) + ζ (Sum.inr 1)) •
            TensorProduct.map LinearMap.id
              (Finsupp.lsingle 1 ∘ₗ FunLike.evalLinearMap (ZMod 2) (Fin 2 →₀ ZMod 2) 0)) := by
  ext x k g
  obtain ⟨⟨y, m⟩, rfl⟩ := (H.addBasepointGeneratorEquiv r₀).surjective g
  by_cases hxy : x = y
  · subst hxy
    fin_cases k <;> fin_cases m <;>
      simp [H.hatCurveCoefficient_sumCircleTimesSphere_self r₀ hr₀,
        hN.hatCurveCoefficient_sumCircleTimesSphere_zero_one_self r₀ hW hr₀,
        H.hatCurveCoefficient_sumCircleTimesSphere_one_zero r₀ hr₀,
        finsuppTensorFinsupp'_apply_apply]
  · fin_cases k <;> fin_cases m <;>
      simp [H.hatCurveCoefficient_sumCircleTimesSphere_self r₀ hr₀,
        hN.hatCurveCoefficient_sumCircleTimesSphere_zero_one_of_ne r₀ hW hr₀ _ hxy,
        H.hatCurveCoefficient_sumCircleTimesSphere_one_zero r₀ hr₀,
        finsuppTensorFinsupp'_apply_apply, hxy]

end ConnectedSum

/-! ### $`k` connected sums -/

section Iterate

/-- The weight of the curve $`\gamma_v` on the $`\alpha`-arcs of the {lean}`k`-fold connected sum
with $`S^1 \times S^2` ({name}`TauCeti.HeegaardRegionSystem.iterateSumCircleTimesSphere`): it
crosses the $`\alpha`-arc from the new point $`p` of the $`i`-th new $`\alpha`-circle $`v(i)` times
modulo two, and no other $`\alpha`-arc. So $`\gamma_v` is the sum of $`v(i)` copies of a curve dual
to the $`i`-th new $`\alpha`-circle, which crosses it once. -/
def iterateSumCircleTimesSphereDualWeight :
    ∀ k, (Fin k → ZMod 2) → IteratedSum Point (Fin 2) k → ZMod 2
  | 0, _ => 0
  | k + 1, v => Sum.elim (iterateSumCircleTimesSphereDualWeight k (Fin.init v))
      ![v (Fin.last k), 0]

/-- No curve crosses the $`\alpha`-arcs of the original diagram. -/
@[simp]
theorem iterateSumCircleTimesSphereDualWeight_zero (v : Fin 0 → ZMod 2) :
    iterateSumCircleTimesSphereDualWeight (Point := Point) 0 v = 0 :=
  (rfl)

/-- On the $`(k + 1)`-fold connected sum, the weight is that of the first {lean}`k` entries of
{lean}`v` on the old $`\alpha`-arcs, {lean}`v (Fin.last k)` on the arc from $`p` of the last new
$`\alpha`-circle, and zero on its arc from $`q`. -/
theorem iterateSumCircleTimesSphereDualWeight_succ (k : ℕ) (v : Fin (k + 1) → ZMod 2) :
    iterateSumCircleTimesSphereDualWeight (Point := Point) (k + 1) v =
      Sum.elim (iterateSumCircleTimesSphereDualWeight k (Fin.init v)) ![v (Fin.last k), 0] :=
  (rfl)

variable [Fintype Point] [DecidableEq Region] [Fintype Region] {χ : Region → ℤ} {r₀ : Region}

variable {H} in
/-- *The dual curves on the {lean}`k`-fold connected sum with $`S^1 \times S^2`.* In the
{lean}`k`-fold connected sum of a nice weakly admissible diagram with $`S^1 \times S^2`, each sum
taken in a region containing a basepoint, the curve $`\gamma_v` sends the generator
$`(x, \varepsilon)` to the sum, over the new $`\alpha`-circles $`i` on which {lean}`ε` chooses the
point $`p = 0`, of $`v(i)` times the generator choosing $`q = 1` there instead. -/
theorem IsNice.hatCurveAction_iterateSumCircleTimesSphere_single (hN : H.IsNice χ)
    (hW : H.WeaklyAdmissible) (hr₀ : r₀ ∈ Set.range H.basepoint) (x : H.Generator) :
    ∀ (k : ℕ) (v : Fin k → ZMod 2) (ε : Fin k → Fin 2),
      (H.iterateSumCircleTimesSphere r₀ k).hatCurveAction (iterateSumCircleTimesSphereEuler χ r₀ k)
          (iterateSumCircleTimesSphereDualWeight k v)
          (Finsupp.single (H.iterateSumCircleTimesSphereGenerator r₀ x k ε) 1) =
        ∑ i, if ε i = 0 then
          Finsupp.single (H.iterateSumCircleTimesSphereGenerator r₀ x k (update ε i 1)) (v i)
          else 0
  | 0, v, ε => by
    rw [iterateSumCircleTimesSphereDualWeight_zero, hatCurveAction_zero]
    simp
  | k + 1, v, ε => by
    -- Split off the last connected sum, and use the action on one connected sum.
    have hN' := (isNice_iterateSumCircleTimesSphere_iff hr₀ k).mpr hN
    have hW' := (weaklyAdmissible_iterateSumCircleTimesSphere_iff H r₀ k).mpr hW
    have hr₀' := H.inl_mem_range_basepoint_iterateSumCircleTimesSphere hr₀ k
    have hsum := LinearMap.congr_fun
      (hN'.hatCurveAction_sumCircleTimesSphere_comp_addBasepointChainEquiv _ hW' hr₀'
        (Sum.elim (iterateSumCircleTimesSphereDualWeight k (Fin.init v)) ![v (Fin.last k), 0]))
      (Finsupp.single (H.iterateSumCircleTimesSphereGenerator r₀ x k (Fin.init ε)) 1 ⊗ₜ
        Finsupp.single (ε (Fin.last k)) 1)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      addBasepointChainEquiv_single_tmul_single, mul_one, Sum.elim_comp_inl, Sum.elim_inr,
      Matrix.cons_val_zero, Matrix.cons_val_one, add_zero] at hsum
    rw [iterateSumCircleTimesSphereGenerator_succ, iterateSumCircleTimesSphereEuler_succ,
      iterateSumCircleTimesSphereDualWeight_succ]
    refine hsum.trans ?_
    simp only [LinearMap.add_apply, LinearMap.smul_apply, TensorProduct.map_tmul,
      LinearMap.id_apply]
    rw [IsNice.hatCurveAction_iterateSumCircleTimesSphere_single hN hW hr₀ x k,
      Fin.sum_univ_castSucc]
    simp only [TensorProduct.sum_tmul, map_add, map_sum, map_smul]
    congr 1
    · -- Moving to `q` on one of the first `k` new curves keeps the last new point.
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [iterateSumCircleTimesSphereGenerator_succ, Fin.init_update_castSucc,
        update_of_ne (Fin.castSucc_lt_last j).ne']
      -- The two sides are chains of the same generators, written once for the `(k + 1)`-fold sum
      -- and once for the diagram with an added basepoint, whose generators are the same; `simp`
      -- leaves the identification of these two chain groups to `rfl`.
      by_cases h : ε j.castSucc = 0
      · simp [Fin.init, h]
        rfl
      · simp [Fin.init, h]
        rfl
    · -- Moving to `q` on the last new curve is the term `σ` of the action on one connected sum.
      rw [iterateSumCircleTimesSphereGenerator_succ, Fin.init_update_last, update_self]
      by_cases h : ε (Fin.last k) = 0
      · simp [h]
        rfl
      · simp [h]
        rfl

end Iterate

/-! ### $`\#^k (S^1 \times S^2)` -/

section LensSpace

variable {k : ℕ}

/-- *The dual curves on the diagram of $`\#^k (S^1 \times S^2)`.* In the {lean}`k`-fold connected
sum of the genus-one diagram of $`S^3` with $`S^1 \times S^2`, the curve $`\gamma_v` sends the
generator choosing $`q` on the curves of {lean}`s` to the sum, over the $`i \notin s`, of $`v(i)`
times the generator of $`\operatorname{insert}(i, s)`. -/
theorem hatCurveAction_iterateSumCircleTimesSphereLensSpaceGenerator (v : Fin k → ZMod 2)
    (s : Finset (Fin k)) :
    ((lensSpace 1 1 0).iterateSumCircleTimesSphere 0 k).hatCurveAction
        (iterateSumCircleTimesSphereEuler 1 0 k) (iterateSumCircleTimesSphereDualWeight k v)
        (Finsupp.single (iterateSumCircleTimesSphereLensSpaceGenerator k s) 1) =
      ∑ i, if i ∈ s then 0 else
        Finsupp.single (iterateSumCircleTimesSphereLensSpaceGenerator k (insert i s)) (v i) := by
  rw [iterateSumCircleTimesSphereLensSpaceGenerator_def,
    isNice_lensSpace.hatCurveAction_iterateSumCircleTimesSphere_single weaklyAdmissible_lensSpace
      ⟨(), lensSpace_basepoint ()⟩]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ s
  · simp [hi]
  · have hupdate : update (fun j => if j ∈ s then (1 : Fin 2) else 0) i 1 =
        fun j => if j ∈ insert i s then 1 else 0 := by
      funext j
      by_cases hj : j = i
      · simp [hj]
      · simp [hj]
    simp [hi, hupdate, iterateSumCircleTimesSphereLensSpaceGenerator_def]

/-- The hat differential of the diagram of $`\#^k (S^1 \times S^2)` vanishes, so the action of every
curve commutes with it. -/
theorem hatCurveAction_comp_hatDifferential_iterateSumCircleTimesSphere_lensSpace
    (ζ : IteratedSum (ZMod 1) (Fin 2) k → ZMod 2) :
    ((lensSpace 1 1 0).iterateSumCircleTimesSphere 0 k).hatCurveAction
        (iterateSumCircleTimesSphereEuler 1 0 k) ζ ∘ₗ
      ((lensSpace 1 1 0).iterateSumCircleTimesSphere 0 k).hatDifferential
        (iterateSumCircleTimesSphereEuler 1 0 k) =
      ((lensSpace 1 1 0).iterateSumCircleTimesSphere 0 k).hatDifferential
          (iterateSumCircleTimesSphereEuler 1 0 k) ∘ₗ
        ((lensSpace 1 1 0).iterateSumCircleTimesSphere 0 k).hatCurveAction
          (iterateSumCircleTimesSphereEuler 1 0 k) ζ := by
  simp

/-- On chains, sending the generator of $`s` to $`e_s` intertwines the curve $`\gamma_v` with left
multiplication by {lean}`v` in the exterior algebra. -/
private theorem repr_symm_domLCongr_hatCurveAction (v : Fin k → ZMod 2)
    (c : ((lensSpace 1 1 0).iterateSumCircleTimesSphere 0 k).Generator →₀ ZMod 2) :
    (Pi.basisFun (ZMod 2) (Fin k)).ExteriorAlgebra.repr.symm
        (Finsupp.domLCongr (R := ZMod 2) (iterateSumCircleTimesSphereLensSpaceGeneratorEquiv k).symm
          (((lensSpace 1 1 0).iterateSumCircleTimesSphere 0 k).hatCurveAction
            (iterateSumCircleTimesSphereEuler 1 0 k) (iterateSumCircleTimesSphereDualWeight k v)
            c)) =
      ExteriorAlgebra.ι (ZMod 2) v * (Pi.basisFun (ZMod 2) (Fin k)).ExteriorAlgebra.repr.symm
        (Finsupp.domLCongr (R := ZMod 2) (iterateSumCircleTimesSphereLensSpaceGeneratorEquiv k).symm
          c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => simp only [map_add, hc, hd, mul_add]
  | single g a =>
    obtain ⟨s, rfl⟩ := (iterateSumCircleTimesSphereLensSpaceGenerator_bijective k).2 g
    -- Expand `v` in the standard basis; over `ZMod 2` the shuffle signs of
    -- `TauCeti.ExteriorAlgebra.ι_mul_basis` are all `1`.
    have hv : ExteriorAlgebra.ι (ZMod 2) v =
        ∑ i, v i • ExteriorAlgebra.ι (ZMod 2) (Pi.basisFun (ZMod 2) (Fin k) i) := by
      conv_lhs => rw [← (Pi.basisFun (ZMod 2) (Fin k)).sum_repr v]
      simp
    have hsign (i : Fin k) (x : ExteriorAlgebra (ZMod 2) (Fin k → ZMod 2)) :
        TauCeti.ExteriorAlgebra.basisEraseSign i (insert i s) • x = x := by
      rcases Int.units_eq_one_or (TauCeti.ExteriorAlgebra.basisEraseSign i (insert i s)) with h | h
      · rw [h, one_smul]
      · rw [h, Units.neg_smul, one_smul, ZModModule.neg_eq_self]
    rw [← Finsupp.smul_single_one, map_smul,
      hatCurveAction_iterateSumCircleTimesSphereLensSpaceGenerator]
    simp only [map_smul, map_sum, Finsupp.domLCongr_single,
      iterateSumCircleTimesSphereLensSpaceGeneratorEquiv_symm_apply, Module.Basis.repr_symm_single,
      one_smul, hv, Finset.sum_mul, smul_mul_assoc, mul_smul_comm, apply_ite, map_zero,
      TauCeti.ExteriorAlgebra.ι_mul_basis, hsign, smul_zero, Finset.smul_sum]

variable {hd : ((lensSpace 1 1 0).iterateSumCircleTimesSphere 0 k).hatDifferential
      (iterateSumCircleTimesSphereEuler 1 0 k) ∘ₗ
    ((lensSpace 1 1 0).iterateSumCircleTimesSphere 0 k).hatDifferential
      (iterateSumCircleTimesSphereEuler 1 0 k) = 0}

/-- *The dual curves act on $`\widehat{HF}(\#^k (S^1 \times S^2)) \cong \Lambda^* \mathbb{F}_2^k` by
exterior multiplication.* Under the identification of $`\widehat{HF}(\#^k (S^1 \times S^2))` with
the exterior algebra $`\Lambda^* \mathbb{F}_2^k`, sending the class of the generator choosing $`q`
on the curves of $`s` to $`e_s`
({name}`TauCeti.HeegaardRegionSystem.hatHomologyIterateSumCircleTimesSphereLensSpaceEquiv`), the map
induced on homology by the curve $`\gamma_v`, the sum of $`v(i)` copies of a curve dual to the
$`i`-th new $`\alpha`-circle, is left multiplication by {lean}`v`. -/
theorem hatHomologyIterateSumCircleTimesSphereLensSpaceEquiv_homologyMap_hatCurveAction
    (v : Fin k → ZMod 2)
    (y : ((lensSpace 1 1 0).iterateSumCircleTimesSphere 0 k).hatHomology
      (iterateSumCircleTimesSphereEuler 1 0 k) hd) :
    hatHomologyIterateSumCircleTimesSphereLensSpaceEquiv k hd
        (LinearMap.homologyMap
          (((lensSpace 1 1 0).iterateSumCircleTimesSphere 0 k).hatCurveAction
            (iterateSumCircleTimesSphereEuler 1 0 k) (iterateSumCircleTimesSphereDualWeight k v))
          hd hd (hatCurveAction_comp_hatDifferential_iterateSumCircleTimesSphere_lensSpace _) y) =
      ExteriorAlgebra.ι (ZMod 2) v *
        hatHomologyIterateSumCircleTimesSphereLensSpaceEquiv k hd y := by
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  rw [hatHomologyIterateSumCircleTimesSphereLensSpaceEquiv_apply,
    hatHomologyIterateSumCircleTimesSphereLensSpaceEquiv_apply, LinearMap.homologyMap_mk,
    LinearMap.homologyEquivOfEqZero_mk, LinearMap.homologyEquivOfEqZero_mk]
  exact repr_symm_domLCongr_hatCurveAction v z

/-- *The action of a dual curve on $`\widehat{HF}(\#^k (S^1 \times S^2))` squares to zero*, as
$`v \land v = 0`. -/
theorem homologyMap_hatCurveAction_iterateSumCircleTimesSphere_lensSpace_comp_self
    (v : Fin k → ZMod 2) :
    LinearMap.homologyMap
        (((lensSpace 1 1 0).iterateSumCircleTimesSphere 0 k).hatCurveAction
          (iterateSumCircleTimesSphereEuler 1 0 k) (iterateSumCircleTimesSphereDualWeight k v))
        hd hd (hatCurveAction_comp_hatDifferential_iterateSumCircleTimesSphere_lensSpace _) ∘ₗ
      LinearMap.homologyMap
        (((lensSpace 1 1 0).iterateSumCircleTimesSphere 0 k).hatCurveAction
          (iterateSumCircleTimesSphereEuler 1 0 k) (iterateSumCircleTimesSphereDualWeight k v))
        hd hd (hatCurveAction_comp_hatDifferential_iterateSumCircleTimesSphere_lensSpace _) =
      0 := by
  refine LinearMap.ext fun y =>
    (hatHomologyIterateSumCircleTimesSphereLensSpaceEquiv k hd).injective ?_
  rw [LinearMap.comp_apply,
    hatHomologyIterateSumCircleTimesSphereLensSpaceEquiv_homologyMap_hatCurveAction,
    hatHomologyIterateSumCircleTimesSphereLensSpaceEquiv_homologyMap_hatCurveAction, ← mul_assoc,
    ExteriorAlgebra.ι_sq_zero, zero_mul, LinearMap.zero_apply, map_zero]

/-- *The actions of two dual curves on $`\widehat{HF}(\#^k (S^1 \times S^2))` commute*, as
$`v \land w = w \land v` modulo two. -/
theorem homologyMap_hatCurveAction_iterateSumCircleTimesSphere_lensSpace_comm
    (v w : Fin k → ZMod 2) :
    LinearMap.homologyMap
        (((lensSpace 1 1 0).iterateSumCircleTimesSphere 0 k).hatCurveAction
          (iterateSumCircleTimesSphereEuler 1 0 k) (iterateSumCircleTimesSphereDualWeight k v))
        hd hd (hatCurveAction_comp_hatDifferential_iterateSumCircleTimesSphere_lensSpace _) ∘ₗ
      LinearMap.homologyMap
        (((lensSpace 1 1 0).iterateSumCircleTimesSphere 0 k).hatCurveAction
          (iterateSumCircleTimesSphereEuler 1 0 k) (iterateSumCircleTimesSphereDualWeight k w))
        hd hd (hatCurveAction_comp_hatDifferential_iterateSumCircleTimesSphere_lensSpace _) =
    LinearMap.homologyMap
        (((lensSpace 1 1 0).iterateSumCircleTimesSphere 0 k).hatCurveAction
          (iterateSumCircleTimesSphereEuler 1 0 k) (iterateSumCircleTimesSphereDualWeight k w))
        hd hd (hatCurveAction_comp_hatDifferential_iterateSumCircleTimesSphere_lensSpace _) ∘ₗ
      LinearMap.homologyMap
        (((lensSpace 1 1 0).iterateSumCircleTimesSphere 0 k).hatCurveAction
          (iterateSumCircleTimesSphereEuler 1 0 k) (iterateSumCircleTimesSphereDualWeight k v))
        hd hd (hatCurveAction_comp_hatDifferential_iterateSumCircleTimesSphere_lensSpace _) := by
  refine LinearMap.ext fun y =>
    (hatHomologyIterateSumCircleTimesSphereLensSpaceEquiv k hd).injective ?_
  simp only [LinearMap.comp_apply,
    hatHomologyIterateSumCircleTimesSphereLensSpaceEquiv_homologyMap_hatCurveAction, ← mul_assoc]
  rw [eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap v w), neg_mul,
    ZModModule.neg_eq_self]

variable {gr : ((lensSpace 1 1 0).iterateSumCircleTimesSphere 0 k).Generator → ℚ}

/-- *The dual curves lower the degree of $`\widehat{HF}(\#^k (S^1 \times S^2))` by one.* For every
Maslov grading {lean}`gr`, the map induced by $`\gamma_v` sends a class of degree
$`gr(\emptyset) - i`, of exterior degree {lean}`i`, to one of degree $`gr(\emptyset) - (i + 1)`. So
each dual curve lowers the degree by one. That degree $`gr(\emptyset) - i` means exterior degree
{lean}`i` is
{name}`IsMaslovGrading.mem_hatHomologyGrading_piece_iterateSumCircleTimesSphere_lensSpace_iff`. -/
theorem IsMaslovGrading.homologyMap_hatCurveAction_iterateSumCircleTimesSphere_lensSpace_mem_piece
    (h : ((lensSpace 1 1 0).iterateSumCircleTimesSphere 0 k).IsMaslovGrading
      (iterateSumCircleTimesSphereEuler 1 0 k) gr) (v : Fin k → ZMod 2) (i : ℕ)
    {y : ((lensSpace 1 1 0).iterateSumCircleTimesSphere 0 k).hatHomology
      (iterateSumCircleTimesSphereEuler 1 0 k) hd}
    (hy : y ∈ (h.hatHomologyGrading hd).piece
      (gr (iterateSumCircleTimesSphereLensSpaceGenerator k ∅) - i)) :
    LinearMap.homologyMap
        (((lensSpace 1 1 0).iterateSumCircleTimesSphere 0 k).hatCurveAction
          (iterateSumCircleTimesSphereEuler 1 0 k) (iterateSumCircleTimesSphereDualWeight k v))
        hd hd (hatCurveAction_comp_hatDifferential_iterateSumCircleTimesSphere_lensSpace _) y ∈
      (h.hatHomologyGrading hd).piece
        (gr (iterateSumCircleTimesSphereLensSpaceGenerator k ∅) - (i + 1)) := by
  rw [← Nat.cast_add_one, h.mem_hatHomologyGrading_piece_iterateSumCircleTimesSphere_lensSpace_iff,
    hatHomologyIterateSumCircleTimesSphereLensSpaceEquiv_homologyMap_hatCurveAction]
  exact TauCeti.ExteriorAlgebra.ι_mul_mem_exteriorPower v
    ((h.mem_hatHomologyGrading_piece_iterateSumCircleTimesSphere_lensSpace_iff i).mp hy)

/-! ### The module structure over the exterior algebra -/

variable (k hd) in
/-- The action of the dual curves on $`\widehat{HF}(\#^k (S^1 \times S^2))`, as a linear map in the
weight: $`v` goes to the map induced on homology by the curve $`\gamma_v`, the sum of $`v(i)` copies
of a curve dual to the $`i`-th new $`\alpha`-circle. It is linear in $`v` because, under the
identification with $`\Lambda^* \mathbb{F}_2^k`, it is left multiplication by $`v`. -/
noncomputable def hatHomologyIterateSumCircleTimesSphereLensSpaceCurveAction :
    (Fin k → ZMod 2) →ₗ[ZMod 2]
      Module.End (ZMod 2) (((lensSpace 1 1 0).iterateSumCircleTimesSphere 0 k).hatHomology
        (iterateSumCircleTimesSphereEuler 1 0 k) hd) where
  toFun v := LinearMap.homologyMap
    (((lensSpace 1 1 0).iterateSumCircleTimesSphere 0 k).hatCurveAction
      (iterateSumCircleTimesSphereEuler 1 0 k) (iterateSumCircleTimesSphereDualWeight k v))
    hd hd (hatCurveAction_comp_hatDifferential_iterateSumCircleTimesSphere_lensSpace _)
  map_add' v w := LinearMap.ext fun y =>
    (hatHomologyIterateSumCircleTimesSphereLensSpaceEquiv k hd).injective <| by
      rw [LinearMap.add_apply, map_add,
        hatHomologyIterateSumCircleTimesSphereLensSpaceEquiv_homologyMap_hatCurveAction,
        hatHomologyIterateSumCircleTimesSphereLensSpaceEquiv_homologyMap_hatCurveAction,
        hatHomologyIterateSumCircleTimesSphereLensSpaceEquiv_homologyMap_hatCurveAction, map_add,
        add_mul]
  map_smul' a v := LinearMap.ext fun y =>
    (hatHomologyIterateSumCircleTimesSphereLensSpaceEquiv k hd).injective <| by
      rw [RingHom.id_apply, LinearMap.smul_apply, map_smul,
        hatHomologyIterateSumCircleTimesSphereLensSpaceEquiv_homologyMap_hatCurveAction,
        hatHomologyIterateSumCircleTimesSphereLensSpaceEquiv_homologyMap_hatCurveAction, map_smul,
        smul_mul_assoc]

@[simp]
theorem hatHomologyIterateSumCircleTimesSphereLensSpaceCurveAction_apply (v : Fin k → ZMod 2) :
    hatHomologyIterateSumCircleTimesSphereLensSpaceCurveAction k hd v =
      LinearMap.homologyMap
        (((lensSpace 1 1 0).iterateSumCircleTimesSphere 0 k).hatCurveAction
          (iterateSumCircleTimesSphereEuler 1 0 k) (iterateSumCircleTimesSphereDualWeight k v))
        hd hd (hatCurveAction_comp_hatDifferential_iterateSumCircleTimesSphere_lensSpace _) :=
  (rfl)

variable (k hd) in
/-- *The action of the exterior algebra on $`\widehat{HF}(\#^k (S^1 \times S^2))`.* The vector $`v`
of $`\mathbb{F}_2^k` acts by the map induced by the curve $`\gamma_v`
({name}`TauCeti.HeegaardRegionSystem.hatHomologyIterateSumCircleTimesSphereLensSpaceCurveAction`).
These maps square to zero
({name}`homologyMap_hatCurveAction_iterateSumCircleTimesSphere_lensSpace_comp_self`), so the action
extends to the exterior algebra $`\Lambda^* \mathbb{F}_2^k` ({name}`ExteriorAlgebra.lift`). -/
noncomputable def hatHomologyIterateSumCircleTimesSphereLensSpaceExteriorAction :
    ExteriorAlgebra (ZMod 2) (Fin k → ZMod 2) →ₐ[ZMod 2]
      Module.End (ZMod 2) (((lensSpace 1 1 0).iterateSumCircleTimesSphere 0 k).hatHomology
        (iterateSumCircleTimesSphereEuler 1 0 k) hd) :=
  ExteriorAlgebra.lift (ZMod 2)
    ⟨hatHomologyIterateSumCircleTimesSphereLensSpaceCurveAction k hd, fun v =>
      homologyMap_hatCurveAction_iterateSumCircleTimesSphere_lensSpace_comp_self v⟩

/-- The exterior algebra acts on $`\widehat{HF}(\#^k (S^1 \times S^2))` through the dual curves:
{lean}`v` acts by the map induced by the curve $`\gamma_v`. -/
@[simp]
theorem hatHomologyIterateSumCircleTimesSphereLensSpaceExteriorAction_ι (v : Fin k → ZMod 2) :
    hatHomologyIterateSumCircleTimesSphereLensSpaceExteriorAction k hd
        (ExteriorAlgebra.ι (ZMod 2) v) =
      hatHomologyIterateSumCircleTimesSphereLensSpaceCurveAction k hd v :=
  ExteriorAlgebra.lift_ι_apply ..

/-- *$`\widehat{HF}(\#^k (S^1 \times S^2))` is the exterior algebra $`\Lambda^* \mathbb{F}_2^k` as a
module over it.* The identification
$`\widehat{HF}(\#^k (S^1 \times S^2)) \simeq \Lambda^* \mathbb{F}_2^k` is linear over the exterior
algebra, acting on $`\widehat{HF}(\#^k (S^1 \times S^2))` through the dual curves and on itself by
left multiplication. So $`\widehat{HF}(\#^k (S^1 \times S^2))` is free of rank one over
$`\Lambda^* \mathbb{F}_2^k`, generated by the class of the top generator, which chooses $`p` on
every new curve. -/
theorem hatHomologyIterateSumCircleTimesSphereLensSpaceEquiv_exteriorAction
    (a : ExteriorAlgebra (ZMod 2) (Fin k → ZMod 2))
    (y : ((lensSpace 1 1 0).iterateSumCircleTimesSphere 0 k).hatHomology
      (iterateSumCircleTimesSphereEuler 1 0 k) hd) :
    hatHomologyIterateSumCircleTimesSphereLensSpaceEquiv k hd
        (hatHomologyIterateSumCircleTimesSphereLensSpaceExteriorAction k hd a y) =
      a * hatHomologyIterateSumCircleTimesSphereLensSpaceEquiv k hd y := by
  induction a using ExteriorAlgebra.induction generalizing y with
  | algebraMap r => simp [Algebra.algebraMap_eq_smul_one]
  | ι v =>
    rw [hatHomologyIterateSumCircleTimesSphereLensSpaceExteriorAction_ι,
      hatHomologyIterateSumCircleTimesSphereLensSpaceCurveAction_apply,
      hatHomologyIterateSumCircleTimesSphereLensSpaceEquiv_homologyMap_hatCurveAction]
  | mul a b ha hb => rw [map_mul, mul_apply_eq_comp, ha, hb, mul_assoc]
  | add a b ha hb => rw [map_add, LinearMap.add_apply, map_add, ha, hb, add_mul]

end LensSpace

end HeegaardRegionSystem

end TauCeti
