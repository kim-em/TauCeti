/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.IntegralLattice.Discriminant.ModTwo
public import TauCeti.LinearAlgebra.IntegralLattice.Isometry.SpinorNorm
public import TauCeti.LinearAlgebra.IntegralLattice.Orthogonal.HyperbolicPlaneModTwo
public import TauCeti.LinearAlgebra.IntegralLattice.RootLattice.TypeE.Basic
import Mathlib.Algebra.Field.ZMod
import TauCeti.Algebra.Module.Torsion.Int
import TauCeti.LinearAlgebra.QuadraticForm.CartanDieudonne.CharTwo
import scripts.DocRoles

set_option doc.verso true

/-!
# Surjectivity of $`O(M(2)) \to O(q_{M(2)})` for $`M = U \oplus E_8(-1)`, and for $`U \oplus M(2)`

Let $`M` be an even unimodular lattice and $`M(2) = 2 \cdot M` its rescaling by two. The
discriminant form of $`M(2)` is the quadratic space $`M / 2M` over $`\mathbb{F}_2` with the form
$`Q_2(x \bmod 2) = B(x, x) / 2 \bmod 2`, whose polar form is nondegenerate, and an isometry of $`M`
acts on it by reduction modulo two
({name}`TauCeti.IntegralLattice.IsUnimodular.discriminantOrthogonalGroupEquivModTwo`). The
reflection in a vector of norm $`\pm2` reduces to the orthogonal transvection in its class. By
Dieudonné's theorem the transvections generate the orthogonal group of $`M / 2M` unless it is the
sum of two hyperbolic planes, which can only happen in rank four. So when $`M` has rank other than
four and every class of $`M / 2M` with $`Q_2 = 1` contains a vector of norm $`\pm2`, every isometry
of the discriminant form of $`M(2)` is induced by an integral isometry of $`M(2)`.

For $`M = U \oplus N` with $`N` even unimodular, every class with $`Q_2 = 1` contains a vector of
norm $`-2`
({name}`TauCeti.IntegralLattice.mk_mem_normClassesModTwo_neg_two_hyperbolicPlane_orthogonalSum_iff`).
In particular $`O(S) \to O(q_S)` is surjective for every even lattice $`S` isometric to
$`U(2) \oplus E_8(-2) = (U \oplus E_8(-1))(2)`, the invariant lattice of the involution of the K3
lattice whose quotients are the Enriques surfaces. For such $`S` the group $`O(q_S)` is therefore
the quotient of $`O(S)` by its discriminant kernel, the kernel of $`O(S) \to O(q_S)`
({name}`TauCeti.IntegralLattice.Isometry.ker_discriminantOrthogonalHom`).

Adding the unimodular hyperbolic plane $`U` does not change the discriminant form, and surjectivity
passes to the orthogonal sum
({name}`TauCeti.IntegralLattice.IsUnimodular.discriminantOrthogonalHom_orthogonalSum_surjective`).
So $`O(T) \to O(q_T)` is surjective as well for every even lattice $`T` isometric to
$`U \oplus U(2) \oplus E_8(-2)`, the anti-invariant lattice of the same involution.

The reflection in a vector of norm $`2` acts trivially on the discriminant group and has real spinor
norm $`-1`. So whenever $`O(L) \to O(q_L)` is surjective and $`L` has a vector of norm $`2`, the
restriction of $`O(L) \to O(q_L)` to the kernel $`O^+(L)` of the real spinor norm
({name}`TauCeti.IntegralLattice.realSpinorKernel`) is surjective too. This applies to $`T`, whose
summand $`U` contains the vector $`e + f` of norm $`2`: $`O^+(T) \to O(q_T)` is surjective.

## Main results

* {forward}`TauCeti.IntegralLattice.IsUnimodular.discriminantOrthogonalHom_smul_two_surjective`: for
  an even unimodular $`M` of rank other than four whose classes with $`Q_2 = 1` all contain vectors
  of norm $`\pm2`, $`O(M(2)) \to O(q_{M(2)})` is surjective.
* {forward (full := TauCeti.IntegralLattice.discriminantOrthogonalHom_smul_two_hyperbolicPlane_orthogonalSum_surjective)}`discriminantOrthogonalHom_smul_two_hyperbolicPlane_orthogonalSum_surjective`:
  the same for $`M = U \oplus N` with $`N` even unimodular of rank other than two.
* {forward}`TauCeti.IntegralLattice.discriminantOrthogonalHom_surjective_of_isometry_scale_two`:
  $`O(S) \to O(q_S)` is surjective for every even nondegenerate $`S` isometric to
  $`U(2) \oplus E_8(-2)`.
* {forward (full := TauCeti.IntegralLattice.discriminantOrthogonalHom_surjective_of_isometry_hyperbolicPlane_orthogonalSum_scale_two)}`discriminantOrthogonalHom_surjective_of_isometry_hyperbolicPlane_orthogonalSum_scale_two`:
  $`O(T) \to O(q_T)` is surjective for every even nondegenerate $`T` isometric to
  $`U \oplus U(2) \oplus E_8(-2)`.
* {forward}`TauCeti.IntegralLattice.map_realSpinorKernel_eq_top`: if $`O(L) \to O(q_L)` is
  surjective and $`L` has a vector of norm $`2`, then $`O^+(L) \to O(q_L)` is surjective.
* {forward (full := TauCeti.IntegralLattice.map_realSpinorKernel_eq_top_of_isometry_hyperbolicPlane_orthogonalSum_scale_two)}`map_realSpinorKernel_eq_top_of_isometry_hyperbolicPlane_orthogonalSum_scale_two`:
  $`O^+(T) \to O(q_T)` is surjective for every even nondegenerate $`T` isometric to
  $`U \oplus U(2) \oplus E_8(-2)`.

## References

* V. Gritsenko and K. Hulek, _Moduli of polarized Enriques surfaces_, §2.
* V. Gritsenko, K. Hulek and G. K. Sankaran, *Abelianisation of orthogonal groups and the
  fundamental group of modular varieties*, J. Algebra 322 (2009), §1.
* V. V. Nikulin, _Integral symmetric bilinear forms and some of their applications_,
  Theorem 3.6.3.
* A. Hunnell, J. Hutchens and N. Schwartz, *On involutions of type O(q,k) over a field of
  characteristic two*, arXiv:1903.09904v3, §3.
-/

public section

open Module

namespace TauCeti.IntegralLattice

variable {V : Type*} [AddCommGroup V] [Module ℚ V] {L : IntegralLattice V}

/-- *Discriminant surjectivity for $`M(2)`.* Let {lean}`L` be an even unimodular lattice of rank
other than four such that every class of $`L / 2L` on which $`Q_2(x \bmod 2) = B(x, x) / 2 \bmod 2`
is $`1` contains a vector of norm $`2` or $`-2`. Then every isometry of the discriminant quadratic
form of $`L(2)` is induced by an isometry of $`L(2)`: the reflections in these vectors already
induce all of them. -/
theorem IsUnimodular.discriminantOrthogonalHom_smul_two_surjective (hu : L.IsUnimodular)
    (hL : L.IsEven) [((2 : ℤ) • L).IsNondegenerate] (hrank : finrank ℤ L ≠ 4)
    (hroot : ∀ c : QuotSMulTop (2 : ℤ) L, (L.quadraticForm hL).reduceModTwo c = 1 →
      c ∈ L.normClassesModTwo 2 ∨ c ∈ L.normClassesModTwo (-2)) :
    Function.Surjective (Isometry.discriminantOrthogonalHom ((2 : ℤ) • L) (hL.smul 2)) := by
  set E := hu.discriminantOrthogonalGroupEquivModTwo hL
  have hH : (Isometry.discriminantOrthogonalHom ((2 : ℤ) • L) (hL.smul 2)).range.map
      E.toMonoidHom = ⊤ := by
    refine QuadraticMap.subgroup_eq_top_of_reflection_mem_of_nondegenerate_polarBilin
      (L.quadraticForm hL).reduceModTwo (nondegenerate_polarBilin_reduceModTwo_quadraticForm hL hu)
      ?_ _ fun v _ ↦ ?_
    · -- the exceptional space of Dieudonné's theorem, two hyperbolic planes, has dimension four
      rintro - ⟨e⟩
      apply hrank
      rw [← finrank_zmod_quotSMulTop_two, e.toLinearEquiv.finrank_eq]
      simp [finrank_pi_fintype]
    have hv : (L.quadraticForm hL).reduceModTwo v = 1 := by
      have := Invertible.ne_zero ((L.quadraticForm hL).reduceModTwo v)
      generalize (L.quadraticForm hL).reduceModTwo v = t at this ⊢
      revert t
      decide
    obtain ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩ :=
      (hroot v hv).imp L.mem_normClassesModTwo.mp L.mem_normClassesModTwo.mp
    · have hx : L.integralNorm x = 2 := by
        exact_mod_cast (L.integralNorm_cast x).trans (mem_vectorsOfNorm.mp hx)
      refine ⟨_, ⟨(rootReflection x hx).smul 2, rfl⟩, ?_⟩
      rw [MulEquiv.coe_toMonoidHom,
        discriminantOrthogonalGroupEquivModTwo_discriminantOrthogonalHom_smul,
        Isometry.reductionModTwoHom_rootReflection]
    · have hx : L.integralNorm x = -2 := by
        exact_mod_cast (L.integralNorm_cast x).trans (mem_vectorsOfNorm.mp hx)
      refine ⟨_, ⟨(negRootReflection x hx).smul 2, rfl⟩, ?_⟩
      rw [MulEquiv.coe_toMonoidHom,
        discriminantOrthogonalGroupEquivModTwo_discriminantOrthogonalHom_smul,
        Isometry.reductionModTwoHom_negRootReflection]
  intro σ
  obtain ⟨_, ⟨g, rfl⟩, hg⟩ := Subgroup.mem_map.mp (hH ▸ Subgroup.mem_top (E σ))
  exact ⟨g, E.injective hg⟩

variable {W : Type*} [AddCommGroup W] [Module ℚ W] {N : IntegralLattice W}

/-- *Discriminant surjectivity for $`(U \oplus N)(2)`.* For an even unimodular lattice {lean}`N` of
rank other than two, every isometry of the discriminant quadratic form of $`(U \oplus N)(2)` is
induced by an isometry of $`(U \oplus N)(2)`, namely by a product of reflections in vectors of norm
$`-2` of $`U \oplus N`. -/
theorem discriminantOrthogonalHom_smul_two_hyperbolicPlane_orthogonalSum_surjective
    (hN : N.IsEven) (hNu : N.IsUnimodular) (hrank : finrank ℤ N ≠ 2)
    [((2 : ℤ) • hyperbolicPlane.orthogonalSum N).IsNondegenerate] :
    Function.Surjective (Isometry.discriminantOrthogonalHom
      ((2 : ℤ) • hyperbolicPlane.orthogonalSum N)
      (((isEven_orthogonalSum_iff _ _).mpr ⟨isEven_hyperbolicPlane, hN⟩).smul 2)) := by
  have hM := (isEven_orthogonalSum_iff _ _).mpr ⟨isEven_hyperbolicPlane, hN⟩
  refine ((isUnimodular_orthogonalSum_iff _ _).mpr ⟨isUnimodular_hyperbolicPlane, hNu⟩)
    |>.discriminantOrthogonalHom_smul_two_surjective hM ?_ fun c hc ↦ Or.inr ?_
  · rw [finrank_orthogonalSum, finrank_carrier, finrank_fin_fun]
    omega
  · induction c using Submodule.Quotient.induction_on with
    | _ x =>
      exact (mk_mem_normClassesModTwo_neg_two_hyperbolicPlane_orthogonalSum_iff hN hNu x).mpr hc

/-- *Discriminant surjectivity for $`U(2) \oplus E_8(-2)`.* For every even nondegenerate lattice
{lean}`S` isometric to the rescaling by two of $`U \oplus E_8(-1)`, every isometry of the
discriminant quadratic form of {lean}`S` is induced by an integral isometry of {lean}`S`: the
homomorphism $`O(S) \to O(q_S)` is surjective. Gritsenko–Hulek, _Moduli of polarized Enriques
surfaces_, §2, as a consequence of Nikulin's Theorem 3.6.3. -/
theorem discriminantOrthogonalHom_surjective_of_isometry_scale_two (S : IntegralLattice V)
    [S.IsNondegenerate] (hS : S.IsEven)
    (e : S.Isometry ((2 : ℤ) • hyperbolicPlane.orthogonalSum (-typeE₈RootLattice))) :
    Function.Surjective (Isometry.discriminantOrthogonalHom S hS) := by
  have := e.isNondegenerate
  rw [Isometry.discriminantOrthogonalHom_surjective_iff hS (e.isEven_iff.mp hS) e]
  refine discriminantOrthogonalHom_smul_two_hyperbolicPlane_orthogonalSum_surjective
    ((isEven_neg_iff _).mpr isEven_typeE₈RootLattice) ?_ ?_
  · exact (isUnimodular_neg_iff _).mpr isUnimodular_typeE₈RootLattice
  · rw [finrank_neg, finrank_carrier, finrank_fin_fun]
    decide

/-- *Discriminant surjectivity for $`U \oplus U(2) \oplus E_8(-2)`.* For every even nondegenerate
lattice {lean}`T` isometric to the orthogonal sum of the hyperbolic plane $`U` and the rescaling by
two of $`U \oplus E_8(-1)`, every isometry of the discriminant quadratic form of {lean}`T` is
induced by an integral isometry of {lean}`T`: the homomorphism $`O(T) \to O(q_T)` is surjective.
Gritsenko–Hulek, _Moduli of polarized Enriques surfaces_, §2. -/
theorem discriminantOrthogonalHom_surjective_of_isometry_hyperbolicPlane_orthogonalSum_scale_two
    (T : IntegralLattice V) [T.IsNondegenerate] (hT : T.IsEven)
    (e : T.Isometry (hyperbolicPlane.orthogonalSum
      ((2 : ℤ) • hyperbolicPlane.orthogonalSum (-typeE₈RootLattice)))) :
    Function.Surjective (Isometry.discriminantOrthogonalHom T hT) := by
  have := e.isNondegenerate
  have hUS := e.isEven_iff.mp hT
  rw [Isometry.discriminantOrthogonalHom_surjective_iff hT hUS e]
  -- `U` is even unimodular, so the case of `U(2) ⊕ E₈(-2)` transfers to `U ⊕ U(2) ⊕ E₈(-2)`.
  have := ((isNondegenerate_orthogonalSum_iff _ _).mp this).2
  have hS := ((isEven_orthogonalSum_iff _ _).mp hUS).2
  exact isUnimodular_hyperbolicPlane.discriminantOrthogonalHom_orthogonalSum_surjective
    isEven_hyperbolicPlane hS
    (discriminantOrthogonalHom_surjective_of_isometry_scale_two _ hS (Isometry.refl _))

/-- *Discriminant surjectivity passes to $`O^+(L)`.* If every isometry of the discriminant quadratic
form of an even nondegenerate lattice {lean}`L` is induced by an isometry of {lean}`L`, and
{lean}`L` has a vector of norm $`2`, then every such isometry is induced by an isometry of {lean}`L`
of real spinor norm $`1`: the image of $`O^+(L)` in $`O(q_L)` is everything. The reflection in the
vector of norm $`2` acts trivially on the discriminant group and has real spinor norm $`-1`. -/
theorem map_realSpinorKernel_eq_top [L.IsNondegenerate] (hL : L.IsEven)
    (hsurj : Function.Surjective (Isometry.discriminantOrthogonalHom L hL))
    (x : L) (hx : L.integralNorm x = 2) :
    (realSpinorKernel L).map (Isometry.discriminantOrthogonalHom L hL) = ⊤ := by
  refine eq_top_iff.mpr fun σ _ ↦ ?_
  obtain ⟨g, rfl⟩ := hsurj σ
  have hr : Isometry.discriminantOrthogonalHom L hL (rootReflection x hx) = 1 := by
    rw [← MonoidHom.mem_ker, Isometry.ker_discriminantOrthogonalHom]
    exact Isometry.rootReflection_mem_discriminantKernel x hx
  rcases Int.units_eq_one_or (Isometry.realSpinorNorm L g) with h | h
  · exact ⟨g, mem_realSpinorKernel_iff.mpr h, rfl⟩
  · refine ⟨g * rootReflection x hx, mem_realSpinorKernel_iff.mpr ?_, ?_⟩
    · rw [map_mul, h, Isometry.realSpinorNorm_rootReflection, neg_one_mul, neg_neg]
    · rw [map_mul, hr, mul_one]

/-- *Discriminant surjectivity for $`O^+(T)`, $`T \cong U \oplus U(2) \oplus E_8(-2)`.* For every
even nondegenerate lattice {lean}`T` isometric to the orthogonal sum of the hyperbolic plane $`U`
and the rescaling by two of $`U \oplus E_8(-1)`, every isometry of the discriminant quadratic form
of {lean}`T` is induced by an isometry of {lean}`T` of real spinor norm $`1`: $`O^+(T) \to O(q_T)`
is surjective. Gritsenko–Hulek, _Moduli of polarized Enriques surfaces_, §2. -/
theorem map_realSpinorKernel_eq_top_of_isometry_hyperbolicPlane_orthogonalSum_scale_two
    (T : IntegralLattice V) [T.IsNondegenerate] (hT : T.IsEven)
    (e : T.Isometry (hyperbolicPlane.orthogonalSum
      ((2 : ℤ) • hyperbolicPlane.orthogonalSum (-typeE₈RootLattice)))) :
    (realSpinorKernel T).map (Isometry.discriminantOrthogonalHom T hT) = ⊤ := by
  -- the vector `e + f` of the summand `U` has norm `2`
  refine map_realSpinorKernel_eq_top hT
    (discriminantOrthogonalHom_surjective_of_isometry_hyperbolicPlane_orthogonalSum_scale_two
      T hT e) (e.symm.carrierEquiv (orthogonalSumInl _ _
      ((1 : ℤ) • hyperbolicPlaneBasis 0 + (1 : ℤ) • hyperbolicPlaneBasis 1))) ?_
  rw [Isometry.integralNorm_carrierEquiv]
  simp [integralNorm_apply, ← gramMatrix_apply]

end TauCeti.IntegralLattice
