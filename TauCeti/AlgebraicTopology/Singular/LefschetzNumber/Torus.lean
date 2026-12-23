/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LefschetzNumber.Basic
public import TauCeti.AlgebraicTopology.Singular.Torus.Exterior
public import TauCeti.Topology.Algebra.Module.Matrix
public import TauCeti.Topology.Category.TopCat.MonObj
import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.Torus
import TauCeti.AlgebraicTopology.Singular.Coefficients.BaseChange
import TauCeti.AlgebraicTopology.Singular.Torus.FirstHomology
import TauCeti.LinearAlgebra.ExteriorPower.Trace
import Mathlib.Algebra.CharP.Algebra
import Mathlib.RingTheory.Flat.TorsionFree
import TauCeti.LinearAlgebra.Matrix.Charpoly.Zeta
import TauCeti.LinearAlgebra.Matrix.Determinant.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The Lefschetz number of a linear endomorphism of a torus

Let $`k` be a field. For a commutative topological monoid $`G` the Pontryagin product of classes of
degree one induces linear maps $`\bigwedge^n H_1(G; k) \to H_n(G; k)`
({name}`TopCat.pontryaginExteriorPower`), natural in continuous homomorphisms. When they are
bijective, as for a torus, a continuous homomorphism $`f : G \to G` acts on $`H_n(G; k)` as
$`\bigwedge^n P` for its action $`P = f_*` on $`H_1(G; k)`
({name}`TopCat.trace_singularHomologyFunctor_map_eq_trace_exteriorPower_map`). If moreover
$`H_1(G; k)` is finite-dimensional, the Lefschetz number of $`f` is therefore the alternating sum of
the traces of the exterior powers of $`P`, which is

$`L(f) = \sum_n (-1)^n \operatorname{tr}(\bigwedge^n P) = \det(1 - P)`

({forward}`ContinuousMap.lefschetzNumber_eq_det_id_sub_of_bijective`, through
{name}`LinearMap.sum_neg_one_pow_mul_trace_exteriorPower_map`).

For $`p \ne 0` the Pontryagin maps of the torus $`T^n` = {forward_lean}`ι → AddCircle p` are
bijective over every commutative ring ({name}`AddCircle.bijective_pontryaginExteriorPower_pi`, in
{module}`TauCeti.AlgebraicTopology.Singular.Torus.Exterior`). An integer matrix
$`A : \operatorname{Matrix}(\iota, \iota, \mathbb{Z})` acts on $`T^n` by the continuous homomorphism
$`x \mapsto A \cdot x` ({name}`Matrix.smulVecHom`), and on $`H_1(T^n; \mathbb{Z}) = \mathbb{Z}^n` by
$`A` ({name}`TauCeti.torusFirstHomologyEquiv_homologyMap_smulVecHom`). Over a field $`k` of
characteristic zero, flat base change carries this to $`H_1(T^n; k)`, so the Lefschetz number of
$`x \mapsto A \cdot x` is

$`L(x \mapsto A \cdot x) = \det (1 - A)`

({forward}`Matrix.lefschetzNumber_smulVecHom`). The torus is path connected, so a translation is
homotopic to the identity, and the affine map $`x \mapsto A \cdot x + c` has the same Lefschetz
number $`\det (1 - A)` ({forward}`Matrix.lefschetzNumber_addRight_comp_smulVecHom`). The iterates of
$`x \mapsto A \cdot x` are the maps of the powers of $`A`
({forward}`Matrix.lefschetzNumber_iterate_smulVecHom`), so its Lefschetz zeta function is
$`\exp\left(\sum_n \det(1 - A^n) t^n / n\right)` ({forward}`Matrix.lefschetzZeta_smulVecHom`). On
the two-torus this is $`\det(1 - t A) / ((1 - t)(1 - \det(A) t))`
({forward}`Matrix.lefschetzZeta_smulVecHom_mul_fin_two`), and for $`\det A = 1` it is
$`\det (1 - t A) / (1 - t)^2` ({forward}`Matrix.lefschetzZeta_smulVecHom_fin_two_of_det_eq_one`).
For Arnold's cat map {forward_lean}`A = !![2, 1; 1, 1]` this is $`(1 - 3 t + t^2) / (1 - t)^2`, and
for the identity of the two-torus it is $`(1 - t)^2 / (1 - t)^2 = 1`.

For $`A` invertible, every fixed point of $`x \mapsto A \cdot x` has the Lefschetz sign
$`\operatorname{sgn} \det (1 - A)`, and there are $`|\det (1 - A)|` of them when
$`\det (1 - A) \ne 0`, so the Lefschetz number computed here is the signed count of the fixed
points: the Lefschetz fixed-point formula holds for every iterate (the theorem
{name (scope := "TauCeti.Dynamics.TorusAutomorphism")}`AddCircle.finsum_sign_det_id_sub_fixedPointDerivative_iterate_generalLinearGroup_smul_eq_lefschetzNumber`,
in {module -checked}`TauCeti.Dynamics.TorusAutomorphism`).

## Main results

* {forward}`ContinuousMap.lefschetzNumber_eq_det_id_sub_of_bijective`: when the Pontryagin maps are
  bijective, $`L(f) = \det(1 - f_*)`, the determinant on $`H_1(G; k)`.
* {forward}`Matrix.lefschetzNumber_smulVecHom`: the Lefschetz number of $`x \mapsto A \cdot x` on
  $`\iota \to \operatorname{AddCircle}(p)` is $`\det (1 - A)`.
* {forward}`Matrix.lefschetzNumber_addRight_comp_smulVecHom`: the Lefschetz number of
  $`x \mapsto A \cdot x + c` is $`\det (1 - A)`.
* {forward}`AddCircle.lefschetzNumber_addRight_pi`: a translation of a torus
  $`\forall i,\ \operatorname{AddCircle}(p(i))` of positive dimension, with arbitrary nonzero
  periods, has Lefschetz number $`0`.
* {forward}`Matrix.lefschetzNumber_iterate_smulVecHom`: the Lefschetz number of its $`n`-th iterate
  is $`\det (1 - A^n)`.
* {forward}`Matrix.lefschetzZeta_smulVecHom`: its Lefschetz zeta function is
  $`\exp\left(\sum_n \det(1 - A^n) t^n / n\right)`.
* {forward}`Matrix.lefschetzZeta_smulVecHom_mul_fin_two`,
  {forward}`Matrix.lefschetzZeta_smulVecHom_fin_two_of_det_eq_one`: the closed forms on the
  two-torus.

## References

* A. Hatcher, [_Algebraic Topology_](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 2.C (the Lefschetz number) and Section 3.C (the Pontryagin ring of a torus).
* E.-N. Ionel and T. H. Parker, _The Gromov invariants of Ruan–Tian and Taubes_, Math. Res. Lett.
  4 (1997), 521–532, Lemma 3.1 (the homological zeta function of a map of a surface).
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory TauCeti

universe u

namespace ContinuousMap

section Exterior

variable {k : Type u} [Field k] {G : Type u} [CommMonoid G] [TopologicalSpace G] [ContinuousMul G]

/-- *The Lefschetz number of a homomorphism of a space whose homology is an exterior algebra.* Let
{lean}`G` be a commutative topological monoid whose Pontryagin maps
$`\bigwedge^n H_1(G; k) \to H_n(G; k)` are bijective in every degree, with $`H_1(G; k)`
finite-dimensional, as for a torus. Then the Lefschetz number of a continuous homomorphism
$`f : G \to G` is $`\det(1 - f_*)`, the determinant on $`H_1(G; k)`. -/
theorem lefschetzNumber_eq_det_id_sub_of_bijective
    (hG : ∀ n, Function.Bijective (TopCat.pontryaginExteriorPower k (TopCat.of G) n))
    [FiniteDimensional k (((singularChains k).obj (TopCat.of G)).homology 1)] (f : G →ₜ* G) :
    f.toContinuousMap.lefschetzNumber k =
      (LinearMap.id - singularHomologyMap k 1 f.toContinuousMap).det := by
  set d := Module.finrank k (((singularChains k).obj (TopCat.of G)).homology 1)
  -- the homology vanishes above degree `d`, where the exterior powers of `H₁(G; k)` vanish
  have hs : ∀ n ∉ Finset.range (d + 1),
      Subsingleton (((singularChains k).obj (TopCat.of G)).homology n) := fun n hn ↦ by
    have : Module.finrank k (⋀[k]^n (((singularChains k).obj (TopCat.of G)).homology 1)) = 0 := by
      rw [exteriorPower.finrank_eq, Nat.choose_eq_zero_of_lt (by simpa using hn)]
    have hsub : Subsingleton (⋀[k]^n (((singularChains k).obj (TopCat.of G)).homology 1)) :=
      Module.finrank_zero_iff.1 this
    -- `singularChains k` computes the singular homology functor with coefficients `k = 𝟙_`
    exact @Equiv.subsingleton _ _ (LinearEquiv.ofBijective _ (hG n)).symm.toEquiv hsub
  rw [lefschetzNumber_eq_sum hs, ← LinearMap.sum_neg_one_pow_mul_trace_exteriorPower_map]
  simp_rw [singularHomologyMap_eq_singularHomologyFunctor_map]
  exact Finset.sum_congr rfl fun n _ ↦ congrArg _
    (TopCat.trace_singularHomologyFunctor_map_eq_trace_exteriorPower_map
      (TopCat.ofHom f.toContinuousMap) (hG n))

end Exterior

end ContinuousMap

namespace Matrix

open ContinuousMap

variable {ι : Type} [Fintype ι] [DecidableEq ι] {p : ℝ}

/-- The map $`x \mapsto A \cdot x` of the torus {lean}`ι → AddCircle p`, as a continuous
homomorphism of its multiplicative form. -/
private def smulVecHomMul (A : Matrix ι ι ℤ) :
    Multiplicative (ι → AddCircle p) →ₜ* Multiplicative (ι → AddCircle p) where
  toMonoidHom :=
    (A.smulVecHom (AddCircle p) : (ι → AddCircle p) →+ (ι → AddCircle p)).toMultiplicative
  continuous_toFun := continuous_ofAdd.comp ((A.smulVecHom (AddCircle p)).continuous.comp
    continuous_toAdd)

/-- The map $`x \mapsto A \cdot x` acts on $`H_1(T^n; \mathbb{Z}) = \mathbb{Z}^n` by {lean}`A`, so
$`\det(1 - f_*) = \det(1 - A)` there. -/
private theorem det_id_sub_singularHomologyMap_smulVecHom_int (A : Matrix ι ι ℤ) (hp : p ≠ 0) :
    (LinearMap.id - singularHomologyMap ℤ 1
        (A.smulVecHom (AddCircle p)).toContinuousMap).det = (1 - A).det := by
  let e := torusFirstHomologyEquiv (fun _ : ι ↦ p) fun _ ↦ hp
  have h : e.conj (LinearMap.id - singularHomologyMap ℤ 1
      (A.smulVecHom (AddCircle p)).toContinuousMap) = toLin' (1 - A) := by
    rw [map_sub, LinearEquiv.conj_id, torusFirstHomologyEquiv_conj_singularHomologyMap_smulVecHom,
      map_sub, toLin'_apply' 1, mulVecLin_one]
  rw [← LinearMap.det_conj _ e, ← LinearMap.comp_assoc, ← LinearEquiv.conj_apply, h,
    toLin'_apply', det_mulVecLin]

/-- *The Lefschetz number of a linear endomorphism of a torus.* For $`p \ne 0`, an integer matrix
{lean}`A` and a field {lean}`k` of characteristic zero, the map $`x \mapsto A \cdot x` of the torus
{lean}`ι → AddCircle p` has Lefschetz number {lean}`det (1 - A)`: it acts on
$`H_r(T^n; k) = \bigwedge^r k^n` by $`\bigwedge^r A`, and
$`\sum_r (-1)^r \operatorname{tr}(\bigwedge^r A) = \det(1 - A)`. -/
theorem lefschetzNumber_smulVecHom (A : Matrix ι ι ℤ) (k : Type) [Field k] [CharZero k]
    (hp : p ≠ 0) :
    (A.smulVecHom (AddCircle p)).toContinuousMap.lefschetzNumber k =
      ((1 - A).det : k) := by
  have : Module.Free ℤ (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of (ι → AddCircle p))) :=
    .of_equiv (torusFirstHomologyEquiv (fun _ : ι ↦ p) fun _ ↦ hp).symm
  have : Module.Finite ℤ (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of (ι → AddCircle p))) :=
    .equiv (torusFirstHomologyEquiv (fun _ : ι ↦ p) fun _ ↦ hp).symm
  -- `Multiplicative (ι → AddCircle p)` is a type synonym carrying the topology of the torus, and
  -- `smulVecHomMul A` is `x ↦ A • x` read on it
  have : FiniteDimensional k
      (((singularChains k).obj (TopCat.of (Multiplicative (ι → AddCircle p)))).homology 1) :=
    .equiv (TopCat.singularHomologyBaseChangeEquiv ℤ k (TopCat.of (ι → AddCircle p)) 1)
  have h : (A.smulVecHom (AddCircle p)).toContinuousMap.lefschetzNumber k =
      (LinearMap.id - singularHomologyMap k 1
        (A.smulVecHom (AddCircle p)).toContinuousMap).det :=
    lefschetzNumber_eq_det_id_sub_of_bijective
      (AddCircle.bijective_pontryaginExteriorPower_pi ι hp) (smulVecHomMul A)
  -- flat base change from `ℤ` to `k`
  rw [h, ← det_id_sub_singularHomologyMap_smulVecHom_int A hp, ← eq_intCast (algebraMap ℤ k),
    singularHomologyMap_eq_singularHomologyFunctor_map,
    singularHomologyMap_eq_singularHomologyFunctor_map]
  exact TopCat.det_id_sub_singularHomologyMap_eq_algebraMap _ 1

/-- *The Lefschetz numbers of the iterates of a linear endomorphism of a torus.* For $`p \ne 0`, an
integer matrix {lean}`A` and a field {lean}`k` of characteristic zero, the {lean}`n`-th iterate of
the map $`x \mapsto A \cdot x` of the torus {lean}`ι → AddCircle p` has Lefschetz number
$`\det (1 - A^n)`: it is the map of $`A^n`. -/
theorem lefschetzNumber_iterate_smulVecHom (A : Matrix ι ι ℤ) (k : Type) [Field k] [CharZero k]
    (hp : p ≠ 0) (n : ℕ) :
    (⟨(⇑(A.smulVecHom (AddCircle p)))^[n], (A.smulVecHom (AddCircle p)).continuous.iterate n⟩ :
        C(ι → AddCircle p, ι → AddCircle p)).lefschetzNumber k = ((1 - A ^ n).det : k) := by
  have h : (⟨(⇑(A.smulVecHom (AddCircle p)))^[n],
      (A.smulVecHom (AddCircle p)).continuous.iterate n⟩ : C(ι → AddCircle p, ι → AddCircle p)) =
      ((A ^ n).smulVecHom (AddCircle p)).toContinuousMap :=
    ContinuousMap.ext fun x ↦ congrFun (iterate_smulVecHom (AddCircle p) A n) x
  rw [h, lefschetzNumber_smulVecHom _ k hp]

/-- *The Lefschetz number of an affine endomorphism of a torus.* For $`p \ne 0`, an integer matrix
{lean}`A`, a point {lean}`c` and a field {lean}`k` of characteristic zero, the affine map
$`x \mapsto A \cdot x + c` of the torus {lean}`ι → AddCircle p` has Lefschetz number
{lean}`det (1 - A)`: the torus is path connected, so the translation by {lean}`c` is homotopic to
the identity. -/
theorem lefschetzNumber_addRight_comp_smulVecHom (A : Matrix ι ι ℤ) (c : ι → AddCircle p)
    (k : Type) [Field k] [CharZero k] (hp : p ≠ 0) :
    ((ContinuousMap.addRight c).comp
        (A.smulVecHom (AddCircle p)).toContinuousMap).lefschetzNumber k = ((1 - A).det : k) := by
  rw [lefschetzNumber_addRight_comp (PathConnectedSpace.joined 0 c),
    lefschetzNumber_smulVecHom A k hp]

/-- *The Lefschetz zeta function of a linear endomorphism of a torus.* For $`p \ne 0`, an integer
matrix {lean}`A` and a field {lean}`k` of characteristic zero, the map $`x \mapsto A \cdot x` of the
torus {lean}`ι → AddCircle p` has Lefschetz zeta function
$`\exp\left(\sum_n \det(1 - A^n) t^n / n\right)`: its $`n`-th iterate is the map of $`A^n`. -/
theorem lefschetzZeta_smulVecHom (A : Matrix ι ι ℤ) (k : Type) [Field k] [Algebra ℚ k]
    (hp : p ≠ 0) :
    (A.smulVecHom (AddCircle p)).toContinuousMap.lefschetzZeta k =
      (PowerSeries.exp k).subst (PowerSeries.mk fun n ↦ (n : ℚ)⁻¹ • ((1 - A ^ n).det : k)) := by
  have := algebraRat.charZero k
  simp_rw [lefschetzZeta_def, ContinuousAddMonoidHom.coe_toContinuousMap,
    lefschetzNumber_iterate_smulVecHom _ k hp]

/-- *The Lefschetz zeta function of a linear endomorphism of the two-torus.* For $`p \ne 0`, a
$`2 \times 2` integer matrix {lean}`A` and a field {lean}`k` of characteristic zero, the map
$`x \mapsto A \cdot x` of the torus {lean}`Fin 2 → AddCircle p` has Lefschetz zeta function
$`\det(1 - t A) / ((1 - t)(1 - \det(A) t))`, stated without inverses. -/
theorem lefschetzZeta_smulVecHom_mul_fin_two (A : Matrix (Fin 2) (Fin 2) ℤ) (k : Type) [Field k]
    [Algebra ℚ k] (hp : p ≠ 0) :
    (A.smulVecHom (AddCircle p)).toContinuousMap.lefschetzZeta k *
        ((1 - PowerSeries.X) * (1 - PowerSeries.C (A.det : k) * PowerSeries.X)) =
      ((A.map (Int.castRingHom k)).charpolyRev : PowerSeries k) := by
  simp_rw [lefschetzZeta_smulVecHom A k hp, intCast_det_one_sub, Matrix.map_pow]
  rw [Int.cast_det]
  exact subst_exp_det_one_sub_pow_mul_fin_two _

/-- *The Lefschetz zeta function of an area-preserving linear map of the two-torus.* For $`p \ne 0`,
a $`2 \times 2` integer matrix {lean}`A` of determinant one and a field {lean}`k` of characteristic
zero, the map $`x \mapsto A \cdot x` of the torus {lean}`Fin 2 → AddCircle p` has Lefschetz zeta
function $`\det (1 - t A) / (1 - t)^2`. For the identity of the torus it is $`1`. -/
theorem lefschetzZeta_smulVecHom_fin_two_of_det_eq_one {A : Matrix (Fin 2) (Fin 2) ℤ}
    (hA : A.det = 1) (k : Type) [Field k] [Algebra ℚ k] (hp : p ≠ 0) :
    (A.smulVecHom (AddCircle p)).toContinuousMap.lefschetzZeta k =
      ((A.map (Int.castRingHom k)).charpolyRev : PowerSeries k) * PowerSeries.mk 1 ^ 2 := by
  simp_rw [lefschetzZeta_smulVecHom A k hp, intCast_det_one_sub, Matrix.map_pow]
  exact subst_exp_det_one_sub_pow_fin_two_of_det_eq_one ((Int.castRingHom k).det_map_eq_one hA)

end Matrix

namespace AddCircle

/-- *Translations of a torus have Lefschetz number zero.* For nonzero periods $`p(i)`, indexed by a
nonempty finite type, every translation $`x \mapsto x + c` of the torus {lean}`∀ i, AddCircle (p i)`
has Lefschetz number $`0` over every field: it is homotopic to the identity, whose Lefschetz number
is the Euler characteristic $`0` of the torus. So a translation without fixed points, by $`c \ne 0`,
is consistent with the Lefschetz fixed point theorem. -/
theorem lefschetzNumber_addRight_pi {ι : Type u} [Finite ι] [Nonempty ι] {p : ι → ℝ}
    [∀ i, NeZero (p i)] (k : Type u) [Field k] (c : ∀ i, AddCircle (p i)) :
    (ContinuousMap.addRight c).lefschetzNumber k = 0 := by
  rw [ContinuousMap.lefschetzNumber_addRight (PathConnectedSpace.joined 0 c), eulerChar_torus,
    Int.cast_zero]

end AddCircle
