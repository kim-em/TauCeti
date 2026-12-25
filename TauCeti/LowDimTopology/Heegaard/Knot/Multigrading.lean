/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Heegaard.AlexanderGrading
public import TauCeti.LowDimTopology.Heegaard.AlphaComponent
public import TauCeti.LowDimTopology.Heegaard.Knot.Full.Basic
public import TauCeti.LowDimTopology.Heegaard.Periodic.PointStabilization
import scripts.DocRoles

set_option doc.verso true

/-!
# Integrality and differentials of the Alexander multigrading of a link diagram

A link $`L = L_1 \cup \cdots \cup L_{\mathcal{l}}` in a closed three-manifold is presented by a
multi-pointed Heegaard diagram $`(\Sigma, \alpha, \beta, w, z)`, in which every basepoint is a $`w`
or a $`z` of one of the components $`L_q`. The generators of the link Floer complex carry one
Alexander grading for each component. For generators $`x`, $`y` joined by a Whitney disk $`\varphi`,
the $`q`-th grading changes by the multiplicities of $`\varphi` at the basepoints of $`L_q`:

$`A_q(x) - A_q(y) = \sum_{z \in zs q} n_z(\varphi) - \sum_{w \in ws q} n_w(\varphi)`.

The relative multigrading {name}`TauCeti.HeegaardRegionSystem.relativeComponentAlexanderGrading` of
$`ws` and $`zs`, its periodic values
{name}`TauCeti.HeegaardRegionSystem.periodicComponentAlexanderValues` and its additivity,
antisymmetry and filtration properties, and the Alexander function for the $`w`'s given by the total
grading $`\sum_q A_q`
({name}`TauCeti.HeegaardRegionSystem.isAlexanderFunction_sum_relativeComponentAlexanderGrading`),
are in {module}`TauCeti.LowDimTopology.Heegaard.AlexanderGrading`, where the relative Alexander
grading of a knot is its case of a single component with one $`w` and one $`z`. This file proves the
results that use the components of $`\Sigma - \alpha` and the full multi-pointed differential.

In a link diagram in the sense of Ozsváth and Szabó, each component of $`\Sigma - \alpha` contains
exactly one $`w` and one $`z`, both on the same component of the link, so the domain of that
component of $`\Sigma - \alpha` has vanishing multiplicity vector. Every domain from a generator to
itself is a combination of these components plus a domain with multiplicity zero at the $`w`'s, so
the periodic values vanish, and the multigrading is a vector of integers, as soon as the
multiplicity vector vanishes on the latter domains
({forward}`TauCeti.HeegaardRegionSystem.periodicComponentAlexanderValues_eq_bot_of_forall_eq_zero`).
With two or more $`w`'s these need not be zero: if $`A` and $`B` are the components of
$`\Sigma - \alpha` and of $`\Sigma - \beta` through the same $`w`, then $`A - B` is one of them, the
point-stabilization domain of $`w` ({name}`TauCeti.HeegaardRegionSystem.pointStabilizationDomain`).

For a link in a rational homology sphere these are all of them. The diagram
$`(\Sigma, \alpha, \beta, w)`, keeping only the $`w`'s, is a balanced diagram of $`Y`, and its
periodic domains, the domains with multiplicity zero at the $`w`'s whose boundary is a combination
of whole curves, represent $`H_2(Y; \mathbb{Z}) \oplus \mathbb{Z}^{\ell' - 1}`, where
$`\mathcal{l}'` is the number of $`w`'s. When $`H_2(Y; \mathbb{Z}) = 0` they are the combinations of
the point-stabilization domains of the $`w`'s. Since each component of $`\Sigma - \beta` also
contains exactly one $`w` and one $`z` of the same component of the link, these have vanishing
multiplicity vector, and the multigrading is integral
({forward}`TauCeti.HeegaardRegionSystem.periodicComponentAlexanderValues_eq_bot_of_forall_mem_closure`).
The condition $`H_2(Y; \mathbb{Z}) = 0` takes the combinatorial form that the periodic domains of
$`(\Sigma, \alpha, \beta, w)` have rank at most $`\mathcal{l}' - 1`, that is $`b_1(Y) = 0`
({forward}`TauCeti.HeegaardRegionSystem.periodicComponentAlexanderValues_eq_bot_of_finrank_le`), by
{name}`TauCeti.HeegaardRegionSystem.closure_range_pointStabilizationDomain_eq_periodicDomains_iff`.

* A term $`\prod_b X_b^m b \cdot y` of the full multi-pointed differential of $`x`
  ({module}`TauCeti.LowDimTopology.Heegaard.Knot.Full.Basic`) has
  $`A_q(x, y) = \sum_{z \in zs q} m z - \sum_{w \in ws q} m w`
  ({forward (full := TauCeti.HeegaardRegionSystem.relativeComponentAlexanderGrading_eq_of_coeff_fullCoefficient_ne_zero)}`relativeComponentAlexanderGrading_eq_of_coeff_fullCoefficient_ne_zero`),
  so grading the variable $`X_z` of a $`z` on $`L_q` by $`+1` in the $`q`-th grading and that of a
  $`w` on $`L_q` by $`-1`, the full differential preserves every Alexander grading.

As for the knot grading, the comparison of domains with Whitney disks and of the multigrading with
relative spin^c structures is geometric and is not formalized here.

## Main results

* {forward}`TauCeti.HeegaardRegionSystem.periodicComponentAlexanderValues_eq_bot_of_forall_eq_zero`:
  the periodic values vanish for a link diagram when the multiplicity vector vanishes on the
  domains with multiplicity zero at the $`w`'s whose boundary is a combination of whole curves.
* {forward}`TauCeti.HeegaardRegionSystem.periodicComponentAlexanderValues_eq_bot_of_forall_mem_closure`
  and {forward}`TauCeti.HeegaardRegionSystem.periodicComponentAlexanderValues_eq_bot_of_finrank_le`:
  they vanish for a link diagram of a link in a rational homology sphere, stated as the condition
  that the periodic domains of $`(\Sigma, \alpha, \beta, w)` are spanned by the point-stabilization
  domains of the $`w`'s, or that they have rank at most the number of $`w`'s minus one.
* In the namespace {name}`TauCeti.HeegaardRegionSystem`,
  {forward (full := TauCeti.HeegaardRegionSystem.relativeComponentAlexanderGrading_eq_of_coeff_fullCoefficient_ne_zero)}`relativeComponentAlexanderGrading_eq_of_coeff_fullCoefficient_ne_zero`
  and its version modulo the periodic values: the gradings of the terms of the full differential.

## References

* P. Ozsváth and Z. Szabó, *Holomorphic disks, link invariants and the multi-variable Alexander
  polynomial*, Algebr. Geom. Topol. *8* (2008),
  [arXiv:math/0512286](https://arxiv.org/abs/math/0512286), §3: multi-pointed diagrams of links
  and the Alexander multigrading.
* C. Manolescu, P. Ozsváth, Z. Szabó and D. Thurston, _On combinatorial link Floer homology_,
  Geom. Topol. *11* (2007), [arXiv:math/0610559](https://arxiv.org/abs/math/0610559), §2: the
  multigrading computed from several basepoints on each component.
-/

public section

namespace TauCeti

namespace HeegaardRegionSystem

universe u v w

variable {n : ℕ} {Point : Type u} {Region : Type v} {Basepoint : Type w}
  {H : HeegaardRegionSystem n Point Region Basepoint} {K : Type*} {ws zs : K → Finset Basepoint}
  {x y : H.Generator}

/-- *A criterion for an integral Alexander multigrading.* Let {lean}`ι` pick out the $`w`'s of a
link diagram, lying in distinct components of $`\Sigma - \alpha`, and suppose that the domain of
each of these components has vanishing Alexander multiplicity vector, as when it contains exactly
one $`w` and one $`z`, both on the same component of the link. If every domain with multiplicity
zero at the $`w`'s whose boundary is a combination of whole curves has vanishing Alexander
multiplicity vector, then the periodic values vanish: a domain whose boundary is a combination of
whole curves is such a domain plus a combination of these components of $`\Sigma - \alpha`. With two
or more $`w`'s, the domains with multiplicity zero at the $`w`'s include the differences $`A - B` of
the components of $`\Sigma - \alpha` and $`\Sigma - \beta` through the same $`w`, so {lean}`hP` does
not ask them to be zero. -/
theorem periodicComponentAlexanderValues_eq_bot_of_forall_eq_zero {W : Type*} [Finite W]
    {ι : W → Basepoint}
    (hι : ∀ i j, H.SameAlphaComponent (H.basepoint (ι i)) (H.basepoint (ι j)) → i = j)
    (hP : ∀ P : Region → ℤ, H.alphaArcBoundary (H.alphaBoundary P) = 0 →
      H.betaArcBoundary (H.betaBoundary P) = 0 → (∀ i, P (H.basepoint (ι i)) = 0) →
        H.componentAlexanderMultiplicity ws zs P = 0)
    (hA : ∀ i, H.componentAlexanderMultiplicity ws zs
      (H.alphaComponentDomain (H.basepoint (ι i))) = 0) :
    H.periodicComponentAlexanderValues ws zs = ⊥ := by
  have := Fintype.ofFinite W
  refine periodicComponentAlexanderValues_eq_bot_iff.mpr fun E hα hβ => ?_
  -- `E` minus its components of `Σ - α` through the `w`'s vanishes at the `w`'s
  have hE : H.componentAlexanderMultiplicity ws zs E = H.componentAlexanderMultiplicity ws zs
      (∑ i, E (H.basepoint (ι i)) • H.alphaComponentDomain (H.basepoint (ι i))) := by
    rw [← sub_eq_zero, ← map_sub]
    refine hP _ (by simp only [map_sub, map_sum, map_zsmul, hα, smul_zero, Finset.sum_const_zero,
        alphaArcBoundary_alphaBoundary_alphaComponentDomain, sub_zero])
      (by simp only [map_sub, map_sum, map_zsmul, hβ, betaBoundary_alphaComponentDomain,
        smul_zero, Finset.sum_const_zero, sub_zero]) fun j => ?_
    rw [Pi.sub_apply, sum_smul_alphaComponentDomain_basepoint_apply_basepoint hι, sub_self]
  rw [hE, map_sum]
  exact Finset.sum_eq_zero fun i _ => by rw [map_zsmul, hA i, smul_zero]

/-- *The Alexander multigrading of a link in a rational homology sphere is integral.* Let {lean}`ι`
pick out the $`w`'s of a link diagram, lying in distinct components of $`\Sigma - \alpha`, and
suppose that the domains of the components of $`\Sigma - \alpha` and of $`\Sigma - \beta` through
the $`w`'s have vanishing Alexander multiplicity vectors, as when each of them contains exactly one
$`w` and one $`z`, both on the same component of the link. If every domain with multiplicity zero at
the $`w`'s whose boundary is a combination of whole curves is a combination of the
point-stabilization domains of the $`w`'s, the combinatorial form of $`H_2(Y; \mathbb{Z}) = 0`, then
the periodic values vanish. -/
theorem periodicComponentAlexanderValues_eq_bot_of_forall_mem_closure {W : Type*} [Finite W]
    {ι : W → Basepoint}
    (hι : ∀ i j, H.SameAlphaComponent (H.basepoint (ι i)) (H.basepoint (ι j)) → i = j)
    (hY : ∀ P : Region → ℤ, H.alphaArcBoundary (H.alphaBoundary P) = 0 →
      H.betaArcBoundary (H.betaBoundary P) = 0 → (∀ i, P (H.basepoint (ι i)) = 0) →
        P ∈ AddSubgroup.closure (Set.range fun i => H.pointStabilizationDomain (ι i)))
    (hA : ∀ i, H.componentAlexanderMultiplicity ws zs
      (H.alphaComponentDomain (H.basepoint (ι i))) = 0)
    (hB : ∀ i, H.componentAlexanderMultiplicity ws zs
      (H.betaComponentDomain (H.basepoint (ι i))) = 0) :
    H.periodicComponentAlexanderValues ws zs = ⊥ := by
  -- The point-stabilization domains of the `w`'s lie in the kernel of the multiplicity vector.
  have hS : AddSubgroup.closure (Set.range fun i => H.pointStabilizationDomain (ι i)) ≤
      (H.componentAlexanderMultiplicity ws zs).ker :=
    (AddSubgroup.closure_le _).mpr <| Set.range_subset_iff.mpr fun i => by
      rw [SetLike.mem_coe, AddMonoidHom.mem_ker, pointStabilizationDomain_def, map_sub, hA, hB,
        sub_zero]
  exact periodicComponentAlexanderValues_eq_bot_of_forall_eq_zero hι
    (fun P hα hβ hw => hS (hY P hα hβ hw)) hA

/-- *The Alexander multigrading of a link in a rational homology sphere is integral*, with the
condition $`b_1(Y) = 0` stated as a rank. Let {lean}`ι` pick out the $`w`'s of a link diagram, such
that $`(\Sigma, \alpha, \beta, w)`, keeping only the $`w`'s, is a balanced diagram on a connected
surface: every component of $`\Sigma - \alpha` and every component of $`\Sigma - \beta` contains
exactly one $`w`. Suppose that the domains of these components have vanishing Alexander multiplicity
vectors, as when each of them contains exactly one $`z`, on the same component of the link as its
$`w`. If the periodic domains of $`(\Sigma, \alpha, \beta, w)` have rank at most the number of
$`w`'s minus one, then the periodic values vanish. Connectedness is the condition that a domain
without boundary is constant. -/
theorem periodicComponentAlexanderValues_eq_bot_of_finrank_le [Finite Region] {W : Type*}
    [Fintype W] {ι : W → Basepoint}
    (hα : ∀ i j, H.SameAlphaComponent (H.basepoint (ι i)) (H.basepoint (ι j)) → i = j)
    (hαcover : ∀ r, ∃ i, H.SameAlphaComponent r (H.basepoint (ι i)))
    (hβ : ∀ i j, H.SameBetaComponent (H.basepoint (ι i)) (H.basepoint (ι j)) → i = j)
    (hβcover : ∀ r, ∃ i, H.SameBetaComponent r (H.basepoint (ι i)))
    (hconn : ∀ D : Region → ℤ, H.alphaBoundary D = 0 → H.betaBoundary D = 0 → ∀ r r', D r = D r')
    (hrank : Module.finrank ℤ
      (H.mapRegion Function.surjective_id (H.basepoint ∘ ι)).periodicDomains ≤ Fintype.card W - 1)
    (hA : ∀ i, H.componentAlexanderMultiplicity ws zs
      (H.alphaComponentDomain (H.basepoint (ι i))) = 0)
    (hB : ∀ i, H.componentAlexanderMultiplicity ws zs
      (H.betaComponentDomain (H.basepoint (ι i))) = 0) :
    H.periodicComponentAlexanderValues ws zs = ⊥ := by
  -- The diagram keeping only the `w`'s, whose periodic domains are spanned by the
  -- point-stabilization domains.
  have hspan := (closure_range_pointStabilizationDomain_eq_periodicDomains_iff
    (H := H.mapRegion Function.surjective_id (H.basepoint ∘ ι)) (by simpa using hα)
    (by simpa using hαcover) (by simpa using hβ) (by simpa using hβcover)
    (fun D hDα hDβ => hconn D (by simpa using hDα) (by simpa using hDβ))).mpr hrank
  refine periodicComponentAlexanderValues_eq_bot_of_forall_mem_closure hα
    (fun P hPα hPβ hw => ?_) hA hB
  have hP : P ∈ (H.mapRegion Function.surjective_id (H.basepoint ∘ ι)).periodicDomains :=
    (H.mem_periodicDomains_mapRegion_iff Function.surjective_id _).mpr
      ⟨hw, by simpa using hPα, by simpa using hPβ⟩
  rwa [← hspan, funext (H.pointStabilizationDomain_mapRegion_id ι)] at hP

section Differentials

variable [Fintype Point] [DecidableEq Region] [Fintype Region] [Fintype Basepoint]
  {χ : Region → ℤ}

/-- *The full differential preserves the Alexander multigrading*, modulo the periodic values. A term
$`\prod_b X_b^m b` of the full coefficient from {lean}`x` to {lean}`y` has relative Alexander
multigrading $`A_q(x, y) = \sum_{z \in zs q} m z - \sum_{w \in ws q} m w`. -/
theorem coe_relativeComponentAlexanderGrading_eq_of_coeff_fullCoefficient_ne_zero
    {m : Basepoint →₀ ℕ} (h : (H.fullCoefficient χ x y).coeff m ≠ 0) :
    (H.relativeComponentAlexanderGrading ws zs x y :
        (K → ℤ) ⧸ H.periodicComponentAlexanderValues ws zs) =
      ((fun q => ∑ b ∈ zs q, (m b : ℤ) - ∑ b ∈ ws q, (m b : ℤ) : K → ℤ) :
        (K → ℤ) ⧸ H.periodicComponentAlexanderValues ws zs) := by
  obtain ⟨D, hD, hm⟩ := exists_mem_minusDomains_of_coeff_fullCoefficient_ne_zero h
  rw [(mem_minusDomains_iff.mp hD).1.coe_relativeComponentAlexanderGrading_eq]
  congr 1
  ext q
  simp [hm]

/-- *The full differential preserves the Alexander multigrading.* When the periodic values vanish, a
term $`\prod_b X_b^m b` of the full coefficient from {lean}`x` to {lean}`y` has relative Alexander
multigrading $`A_q(x, y) = \sum_{z \in zs q} m z - \sum_{w \in ws q} m w`. Grading
$`\prod_b X_b^m b \cdot y` by $`A_q(y) + \sum_{z \in zs q} m z - \sum_{w \in ws q} m w` in the
{lean}`q`-th grading, the full differential preserves every Alexander grading. -/
theorem relativeComponentAlexanderGrading_eq_of_coeff_fullCoefficient_ne_zero
    (hA : H.periodicComponentAlexanderValues ws zs = ⊥) {m : Basepoint →₀ ℕ}
    (h : (H.fullCoefficient χ x y).coeff m ≠ 0) (q : K) :
    H.relativeComponentAlexanderGrading ws zs x y q =
      ∑ b ∈ zs q, (m b : ℤ) - ∑ b ∈ ws q, (m b : ℤ) := by
  obtain ⟨D, hD, hm⟩ := exists_mem_minusDomains_of_coeff_fullCoefficient_ne_zero h
  simp [(mem_minusDomains_iff.mp hD).1.relativeComponentAlexanderGrading_eq hA, hm]

end Differentials

end HeegaardRegionSystem

end TauCeti
