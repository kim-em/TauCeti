/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.MonoidAlgebra.CosetBasis
public import TauCeti.AlgebraicTopology.DGLocalSystem.Aspherical
public import TauCeti.AlgebraicTopology.UniversalCover.Circle.FundamentalGroup
public import TauCeti.AlgebraicTopology.UniversalCover.Circle.HigherHomotopy
import scripts.DocRoles

set_option doc.verso true

/-!
# Pulling the regular local system of the circle back along $`z \mapsto z^2`

The chain algebra $`C_*(\Omega S^1; R)` of the Moore loops of the circle at $`1` is a DG local
system on $`S^1`, the regular one, a right module over itself. Its pullback along the squaring map
$`f : S^1 \to S^1`, $`z \mapsto z^2`, which fixes $`1`, is the same complex with the loop chains
acting through $`C_*(\Omega f)`
({name (scope := "TauCeti.AlgebraicTopology.DGLocalSystem.Basic")}`TauCeti.DGLocalSystem.pullback`).
So its homology is $`H(\Omega S^1; R)`, a module over $`H(\Omega S^1; R)` through the algebra map
$`H(\Omega f)` that $`C_*(\Omega f)` induces on cohomology. This file shows that this module is free
of rank two, with basis $`1` and the class $`[\gamma]` of the counterclockwise loop $`\gamma`
({forward}`TauCeti.Circle.bijective_cohomologyMap_loopChainMap_sq_add_mul`): every class is uniquely
$`H(\Omega f)(a) + H(\Omega f)(b) [\gamma]`.

The circle is aspherical, so its loop space is homotopy discrete and $`H(\Omega S^1; R)` is the
group ring $`R[\pi_1(S^1)] = R[t, t^{-1}]` in degree zero
({name}`TauCeti.groupAlgebraLoopChainCohomologyAlgEquiv`). Under this identification $`H(\Omega f)`
is the map of group rings induced by $`f` on fundamental groups
({name}`TauCeti.cohomologyMap_loopChainMap_groupAlgebraToLoopChainCohomology`), which is
$`t \mapsto t^2` ({name}`Circle.mapOfEq_pow`). Its image $`R[t^2, t^{-2}]` is the span of the
squares, the classes of even degree ({name}`Circle.mem_range_mapOfEq_pow_iff`), and the classes of
odd degree form the other coset, so $`R[t, t^{-1}] = R[t^2, t^{-2}] \oplus R[t^2, t^{-2}] t`
({name}`TauCeti.MonoidAlgebra.bijective_mapDomain_add_mapDomain_mul_single`). The same holds with
$`[\gamma]` replaced by the class of any loop of odd degree.

This is not the regular module of $`R[t, t^{-1}]`, which is free of rank one: the pullback along a
map of degree two doubles the rank. On homology the pullback is restriction of scalars along
$`H(\Omega f)`, here along the inclusion of $`R[t^2, t^{-2}]`, which is defined because $`f` fixes
the chosen basepoint $`1`.

## Main results

* {forward}`TauCeti.Circle.bijective_mapDomain_mapOfEq_sq_add_mul_single`: $`R[\pi_1(S^1)]` is free
  over itself through $`t \mapsto t^2`, with basis $`1` and any class $`g` of odd degree.
* {forward}`TauCeti.Circle.bijective_cohomologyMap_loopChainMap_sq_add_mul`: the homology of the
  pullback of the regular local system of the circle along $`z \mapsto z^2` is free of rank two over
  $`H(\Omega S^1; R)`, with basis $`1, [\gamma]`.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §§1.4 and 2.3.
-/

public section

noncomputable section

open MonoidAlgebra

namespace TauCeti

namespace Circle

/-- *The group ring of $`\pi_1(S^1)` over itself through $`t \mapsto t^2`.* Let $`\sigma` be the
endomorphism of $`\pi_1(S^1, 1)` induced by $`z \mapsto z^2`, which squares loop classes, and let
{lean}`g` be a loop class of odd degree. Then every element of $`R[\pi_1(S^1, 1)]` is uniquely
$`\sigma(a) + \sigma(b) g`: through $`\sigma`, the group ring is a free module of rank two over
itself, with basis $`1, g`. -/
theorem bijective_mapDomain_mapOfEq_sq_add_mul_single {R : Type*} [Semiring R]
    {g : FundamentalGroup Circle 1}
    (hg : Odd (Circle.fundamentalGroupMulEquiv 1 g).toAdd) :
    Function.Bijective fun ab :
        R[FundamentalGroup Circle 1] × R[FundamentalGroup Circle 1] ↦
      mapDomain (FundamentalGroup.mapOfEq ⟨(· ^ 2), continuous_pow 2⟩ (one_pow 2)) ab.1 +
        mapDomain (FundamentalGroup.mapOfEq ⟨(· ^ 2), continuous_pow 2⟩ (one_pow 2)) ab.2 *
          single g 1 := by
  set e := Circle.fundamentalGroupMulEquiv 1
  -- The squares are the classes of even degree.
  have hmem (x : FundamentalGroup Circle 1) :
      x ∈ (FundamentalGroup.mapOfEq ⟨(· ^ 2), continuous_pow 2⟩ (one_pow 2)).range ↔
        Even (e x).toAdd := by
    rw [Circle.mem_range_mapOfEq_pow_iff, Nat.cast_ofNat, even_iff_two_dvd]
  refine TauCeti.MonoidAlgebra.bijective_mapDomain_add_mapDomain_mul_single _
    (fun x y hxy ↦ ?_) (by rw [hmem]; exact Int.not_even_iff_odd.2 hg) fun x ↦ ?_
  · -- Squaring is injective on `π₁(S¹) ≅ ℤ`.
    rw [Circle.mapOfEq_pow, Circle.mapOfEq_pow] at hxy
    apply e.injective
    have h := congrArg (fun z ↦ (e z).toAdd) hxy
    simp only [map_pow, toAdd_pow, nsmul_eq_mul, Nat.cast_ofNat] at h
    exact Multiplicative.toAdd.injective (by simpa using h)
  · rw [hmem, hmem, map_mul, map_inv, toAdd_mul, toAdd_inv, ← sub_eq_add_neg]
    rcases Int.even_or_odd (e x).toAdd with hx | hx
    · exact Or.inl hx
    · exact Or.inr (hx.sub_odd hg)

/-- *The pullback of the regular local system of the circle along $`z \mapsto z^2`.* Let $`f` be the
squaring map of the circle, which fixes $`1`, and $`H(\Omega f)` the map that $`C_*(\Omega f)`
induces on the cohomology $`H(\Omega S^1; R)` of the chain algebra of the Moore loops at $`1`. Then
every class of $`H(\Omega S^1; R)` is uniquely $`H(\Omega f)(a) + H(\Omega f)(b) [\gamma]`, where
$`[\gamma]` is the class of the point chain of the counterclockwise loop $`\gamma`. So the homology
of the pullback of the regular DG local system along $`f`, which is $`H(\Omega S^1; R)` as a module
through $`H(\Omega f)`, is free of rank two with basis $`1, [\gamma]`. -/
theorem bijective_cohomologyMap_loopChainMap_sq_add_mul {R : Type} [CommRing R] :
    Function.Bijective fun ab : (loopChain_isDGAlgebra Circle 1 R).Cohomology ×
        (loopChain_isDGAlgebra Circle 1 R).Cohomology ↦
      (loopChainMap R ⟨(· ^ 2), continuous_pow 2⟩ (one_pow 2)).cohomologyMap ab.1 +
        (loopChainMap R ⟨(· ^ 2), continuous_pow 2⟩ (one_pow 2)).cohomologyMap ab.2 *
          Ideal.Quotient.mk _
            ⟨cubicalChainPoint (MooreLoopSpace Circle 1) R Circle.expLoop.toMooreLoop,
              (loopChain_isDGAlgebra Circle 1 R).mem_cycles.mpr
                (cubicalChainDifferential_cubicalChainPoint _)⟩ := by
  set E := groupAlgebraLoopChainCohomologyAlgEquiv R (B := Circle) (b := 1)
    (fun _ ↦ inferInstance)
  -- The class of the counterclockwise loop has degree `-1`, which is odd.
  have hg : Odd (Circle.fundamentalGroupMulEquiv 1
      (MooreLoopSpace.fundamentalGroupHom 1 Circle.expLoop.toMooreLoop)).toAdd := by
    rw [MooreLoopSpace.fundamentalGroupHom_toMooreLoop, map_inv,
      Circle.fundamentalGroupMulEquiv_expLoop]
    simp
  -- Through the identification of `H(Ω S¹; R)` with the group ring, the map is the one of
  -- `bijective_mapDomain_mapOfEq_sq_add_mul_single`.
  convert E.bijective.comp ((bijective_mapDomain_mapOfEq_sq_add_mul_single (R := R) hg).comp
    (E.symm.bijective.prodMap E.symm.bijective)) using 1
  funext ⟨a, b⟩
  obtain ⟨a, rfl⟩ := E.surjective a
  obtain ⟨b, rfl⟩ := E.surjective b
  simp only [Function.comp_apply, Prod.map_apply, AlgEquiv.symm_apply_apply, map_add, map_mul]
  simp only [E, groupAlgebraLoopChainCohomologyAlgEquiv_apply,
    cohomologyMap_loopChainMap_groupAlgebraToLoopChainCohomology, mapDomainAlgHom_apply]
  -- The basis element `single [γ] 1` is the class of the point chain of `γ`.
  rw [← of_apply, groupAlgebraToLoopChainCohomology_of_fundamentalGroupHom]

end Circle

end TauCeti
