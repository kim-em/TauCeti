/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.ComplexProjectiveSpace.Grassmannian
public import TauCeti.Topology.ComplexProjectiveSpace.Hopf.Torus.Character
public import TauCeti.Topology.Grassmannian.Tautological
import scripts.DocRoles

set_option doc.verso true

/-!
# The Hopf line is the tautological line $`O(-1)`

The Hopf bundle $`S^{2n+1} \to \mathrm{CP}^n` is a principal $`U(1)`-bundle for the right action
$`v \cdot u = u \cdot v` ({name}`TauCeti.ComplexProjectiveSpace.hopfPrincipalBundle`), and its line
$`S^{2n+1} \times_{U(1)} \mathbb{C}` identifies $`[v \cdot u, w]` with $`[v, u w]`. Through the
homeomorphism $`\mathrm{CP}^n \simeq_{t} \operatorname{Gr}_1(\mathbb{C}^{n+1})`,
$`[v] \mapsto \mathbb{C} \cdot v`
({name}`TauCeti.ComplexProjectiveSpace.homeomorphFiniteGrassmannian`), the point $`[v]` of
$`\mathrm{CP}^n` is the line $`\mathbb{C} \cdot v`, the fibre over it of the tautological line
bundle $`O(-1)`, which is {name}`TauCeti.finiteGrassmannian.Tautological` over $`\mathbb{C}`
with rank $`1` in $`\mathbb{C}^{n+1}`.
This file proves that the Hopf line is $`O(-1)`: the map

$`[v, w] \mapsto w v`

is well defined, since $`[v \cdot u, w] \mapsto w (u v) = (u w) v`, and is a fibrewise
complex-linear isomorphism from the Hopf line over $`[v]` onto the line $`\mathbb{C} \cdot v`
({forward}`TauCeti.ComplexProjectiveSpace.hopfLineEquivTautological`), continuous on total spaces
({forward}`TauCeti.ComplexProjectiveSpace.continuous_hopfLineEquivTautological`). Hence the first
Chern class $`c = c_1(S^{2n+1} \times_{U(1)} \mathbb{C})` of the Hopf line
({name}`TauCeti.ComplexProjectiveSpace.hopfLineFirstChernClass`) is the first Chern class of the
tautological line, pulled back to $`\mathrm{CP}^n`
({forward}`TauCeti.ComplexProjectiveSpace.hopfLineFirstChernClass_eq_tautological`):

$`c = c_1(O(-1))`.

On the finite models $`ET_n = (S^{2n+1})^{\iota} \to BT_n = (\mathrm{CP}^n)^{\iota}` of the
universal bundle of the torus $`T = (S^1)^{\iota}`
({name}`TauCeti.ComplexProjectiveSpace.torusModelPrincipalBundle`), the line of the coordinate
character $`\chi_i(t) = t_i` has class $`p_i^* c`, for the projection
$`p_i : (\mathrm{CP}^n)^{\iota} \to \mathrm{CP}^n`
({name}`TauCeti.ComplexProjectiveSpace.characterFirstChernClass_torusModel_torusCoordinate`).
Therefore it is the class of the pulled back tautological line $`p_i^* O(-1)`
({forward (full := TauCeti.ComplexProjectiveSpace.characterFirstChernClass_torusModel_torusCoordinate_eq_tautological)}`characterFirstChernClass_torusModel_torusCoordinate_eq_tautological`,
in the namespace {name}`TauCeti.ComplexProjectiveSpace`), the dual character $`\chi_i^{-1}` has
class $`-p_i^* c_1(O(-1))`, and the character of weight $`a \in \mathbb{Z}^{\iota}` has class
$`\sum_i a_i p_i^* c_1(O(-1))`. With the hyperplane class $`h_i = c_1(p_i^* O(1))`, the class of the
dual line, this is the sign convention $`u_i = -h_i` for the classes $`u_i` of the coordinate
characters, which generate the cohomology of $`BT`; the comparison of $`c_1(O(1))` with
$`-c_1(O(-1))` is not made here.

## Main definitions

* {forward_lean}`TauCeti.ComplexProjectiveSpace.hopfLineEquivTautological b`: the isomorphism
  $`[v, w] \mapsto w v` from the fibre over $`b` of the Hopf line onto the fibre of $`O(-1)` over
  the line of $`b`.

## Main results

* {forward}`TauCeti.ComplexProjectiveSpace.coe_hopfLineEquivTautological_mk`: the formula
  $`[v, w] \mapsto w v`.
* {forward}`TauCeti.ComplexProjectiveSpace.continuous_hopfLineEquivTautological`: the isomorphism is
  continuous on total spaces.
* {forward}`TauCeti.ComplexProjectiveSpace.hopfLineFirstChernClass_eq_tautological`: $`c_1` of the
  Hopf line is $`c_1(O(-1))`.
* {forward}`TauCeti.ComplexProjectiveSpace.singularCohomologyMap_hopfLineFirstChernClass`: the
  pullback of $`c_1` of the Hopf line along any map $`f` to $`\mathrm{CP}^n` is the pullback of
  $`c_1(O(-1))` along $`f`.
* {forward (full := TauCeti.ComplexProjectiveSpace.characterFirstChernClass_torusModel_torusCoordinate_eq_tautological)}`characterFirstChernClass_torusModel_torusCoordinate_eq_tautological`,
  in the namespace {name}`TauCeti.ComplexProjectiveSpace`: the line of the coordinate character
  $`\chi_i` on the finite torus model has the class of $`p_i^* O(-1)`.
* {forward}`TauCeti.ComplexProjectiveSpace.characterFirstChernClass_torusModel_prod_zpow_eq_tautological`:
  the line of the character of weight $`a` has class $`\sum_i a_i p_i^* c_1(O(-1))`.

## References

* J. W. Milnor and J. D. Stasheff, _Characteristic Classes_, Annals of Mathematics Studies 76,
  Princeton University Press (1974), §14 (the canonical line bundle over $`\mathrm{CP}^n` and its
  first Chern class).
* D. Husemoller, _Fibre Bundles_, 3rd ed., Graduate Texts in Mathematics 20, Springer, 1994,
  Chapter 17, §3 (the canonical line bundle as the line of the Hopf bundle).
* M. F. Atiyah and R. Bott, _The moment map and equivariant cohomology_, Topology 23 (1984), 1–28,
  §2 (the classes of weight lines on $`BT`).
-/

public section

noncomputable section

open Bundle Metric Module MulOpposite

namespace TauCeti.ComplexProjectiveSpace

variable {n : ℕ}

/-- A unit vector $`v` lies on the tautological line over $`[v]`: through
$`\mathrm{CP}^n \simeq_{t} \operatorname{Gr}_1(\mathbb{C}^{n+1})`, the point $`[v]` is the line
$`\mathbb{C} \cdot v`. -/
private theorem coe_mem_tautological {b : ComplexProjectiveSpace n} (p : MapFiber (mk n) b) :
    (p.val : EuclideanSpace ℂ (Fin (n + 1))) ∈
      (homeomorphFiniteGrassmannian n b).toEuclidean.starProjection.range := by
  obtain ⟨v, rfl⟩ := p
  rw [Submodule.range_starProjection, finiteGrassmannian.mem_toEuclidean,
    coe_homeomorphFiniteGrassmannian_mk]
  exact Submodule.mem_span_singleton_self _

/-- The unit vector $`v` of a point of the Hopf fibre over {lean}`b`, as a vector of the
tautological line over {lean}`b`. -/
private def tautologicalVector {b : ComplexProjectiveSpace n} (p : MapFiber (mk n) b) :
    finiteGrassmannian.Tautological ℂ 1 (n + 1) (homeomorphFiniteGrassmannian n b) :=
  ⟨p.val, coe_mem_tautological p⟩

private theorem coe_tautologicalVector {b : ComplexProjectiveSpace n} (p : MapFiber (mk n) b) :
    (tautologicalVector p : EuclideanSpace ℂ (Fin (n + 1))) = p.val :=
  (rfl)

/-- Moving a point of the Hopf fibre by $`u \in U(1)` multiplies its vector by {lean}`u`. -/
private theorem tautologicalVector_op_smul {b : ComplexProjectiveSpace n} (u : Circle)
    (p : MapFiber (mk n) b) : tautologicalVector (op u • p) = (u : ℂ) • tautologicalVector p :=
  Subtype.ext <| by
    rw [SetLike.val_smul, coe_tautologicalVector, coe_tautologicalVector, MapFiber.coe_smul,
      hopfRightAction_op_smul, Circle.coe_smul_sphere]

/-- The vector of a point of the Hopf fibre is not zero: it is a unit vector. -/
private theorem tautologicalVector_ne_zero {b : ComplexProjectiveSpace n}
    (p : MapFiber (mk n) b) : tautologicalVector p ≠ 0 := fun h ↦ by
  have h' : (p.val : EuclideanSpace ℂ (Fin (n + 1))) = 0 := by
    rw [← coe_tautologicalVector, h, ZeroMemClass.coe_zero]
  simpa [h'] using norm_eq_of_mem_sphere p.val

/-- The linear map $`[v, w] \mapsto w v` from the Hopf line over {lean}`b` to the tautological line
over {lean}`b`, descended from the equivariant family $`w \mapsto w v` indexed by the Hopf fibre. -/
private def hopfLineToTautological (b : ComplexProjectiveSpace n) :
    AssociatedBundle Circle (MapFiber (mk n)) ℂ b →ₗ[ℂ]
      finiteGrassmannian.Tautological ℂ 1 (n + 1) (homeomorphFiniteGrassmannian n b) :=
  AssociatedBundle.descendLinearMap ℂ Circle (MapFiber (mk n))
    fun p ↦ LinearMap.toSpanSingleton ℂ _ (tautologicalVector p)

/-- The family $`w \mapsto w v` is equivariant: $`w (u v) = (u w) v`. -/
private theorem toSpanSingleton_tautologicalVector_op_smul {b : ComplexProjectiveSpace n}
    (p : MapFiber (mk n) b) (u : Circle) (w : ℂ) :
    LinearMap.toSpanSingleton ℂ _ (tautologicalVector (op u • p)) w =
      LinearMap.toSpanSingleton ℂ _ (tautologicalVector p) (u • w) := by
  rw [LinearMap.toSpanSingleton_apply, LinearMap.toSpanSingleton_apply,
    tautologicalVector_op_smul, smul_smul, Circle.smul_def, smul_eq_mul, mul_comm]

private theorem hopfLineToTautological_mk {b : ComplexProjectiveSpace n} (p : MapFiber (mk n) b)
    (w : ℂ) : hopfLineToTautological b (AssociatedBundle.mk Circle p w) =
      w • tautologicalVector p :=
  AssociatedBundle.descendLinearMap_mk
    (fun p u w ↦ toSpanSingleton_tautologicalVector_op_smul p u w) p w

private theorem injective_hopfLineToTautological (b : ComplexProjectiveSpace n) :
    Function.Injective (hopfLineToTautological b) :=
  AssociatedBundle.descendLinearMap_injective fun p ↦ smul_left_injective ℂ
    (tautologicalVector_ne_zero p)

/-- *The Hopf line is the tautological line.* Over a point {lean}`b` of $`\mathrm{CP}^n`, the map
$`[v, w] \mapsto w v` is a complex-linear isomorphism from the fibre of the Hopf line
$`S^{2n+1} \times_{U(1)} \mathbb{C}` onto the fibre of the tautological line bundle $`O(-1)` over
the line of {lean}`b` under $`\mathrm{CP}^n \simeq_{t} \operatorname{Gr}_1(\mathbb{C}^{n+1})`
({forward}`TauCeti.ComplexProjectiveSpace.coe_hopfLineEquivTautological_mk`). -/
def hopfLineEquivTautological (b : ComplexProjectiveSpace n) :
    AssociatedBundle Circle (MapFiber (mk n)) ℂ b ≃L[ℂ]
      finiteGrassmannian.Tautological ℂ 1 (n + 1) (homeomorphFiniteGrassmannian n b) :=
  -- The fibres of the Hopf line carry the module topology by
  -- `TauCeti.AssociatedBundle.instIsModuleTopology`, those of `O(-1)` by the instance on
  -- `TauCeti.finiteGrassmannian.Tautological`.
  LinearEquiv.toContinuousLinearEquivOfIsModuleTopology <|
    (hopfLineToTautological b).linearEquivOfInjective (injective_hopfLineToTautological b) <|
      (AssociatedBundle.finrank_eq ℂ Circle ℂ (MapFiber (mk n)) b).trans <| (finrank_self ℂ).trans
        ((finiteGrassmannian.tautologicalEquiv ℂ 1 (n + 1) _).finrank_eq.trans
          (homeomorphFiniteGrassmannian n b).property).symm

/-- *The Hopf line is the tautological line, in a frame*: $`[v, w] \mapsto w v`. -/
@[simp]
theorem coe_hopfLineEquivTautological_mk {b : ComplexProjectiveSpace n} (p : MapFiber (mk n) b)
    (w : ℂ) :
    (hopfLineEquivTautological b (AssociatedBundle.mk Circle p w) :
        EuclideanSpace ℂ (Fin (n + 1))) =
      w • (p.val : EuclideanSpace ℂ (Fin (n + 1))) := by
  rw [hopfLineEquivTautological, LinearEquiv.coe_toContinuousLinearEquivOfIsModuleTopology,
    LinearMap.linearEquivOfInjective_apply, hopfLineToTautological_mk, SetLike.val_smul,
    coe_tautologicalVector]

variable (n) in
/-- *The Hopf line is identified with the tautological line continuously*: the isomorphisms
$`[v, w] \mapsto w v`, over the homeomorphism
$`\mathrm{CP}^n \simeq_{t} \operatorname{Gr}_1(\mathbb{C}^{n+1})`, are continuous on total spaces.
-/
theorem continuous_hopfLineEquivTautological :
    Continuous fun z : TotalSpace ℂ (AssociatedBundle Circle (MapFiber (mk n)) ℂ) ↦
      TotalSpace.mk' (Fin 1 → ℂ) (E := finiteGrassmannian.Tautological ℂ 1 (n + 1))
        (homeomorphFiniteGrassmannian n z.proj) (hopfLineEquivTautological z.proj z.snd) := by
  -- The total space of the Hopf line is an open quotient of `S²ⁿ⁺¹ × ℂ`, and the total space of
  -- the tautological line is embedded in `Gr₁(ℂⁿ⁺¹) × ℂⁿ⁺¹`; read in these, the map is
  -- `(v, w) ↦ (ℂ ∙ v, w v)`.
  refine (AssociatedBundle.isOpenQuotientMap_totalSpaceMk_mk Circle (MapFiber (mk n))
    ℂ).continuous_comp_iff.1 <|
      (isEmbedding_totalSpace_range (Fin 1 → ℂ) _).continuous_iff.2 ?_
  have hv : Continuous fun x : TotalSpace Circle (MapFiber (mk n)) ↦
      (x.snd.val : EuclideanSpace ℂ (Fin (n + 1))) :=
    continuous_subtypeVal.comp ((MapFiber.totalSpaceHomeomorph Circle (mk n)).continuous.congr
      MapFiber.totalSpaceHomeomorph_apply)
  exact (((homeomorphFiniteGrassmannian n).continuous.comp
      (FiberBundle.continuous_proj Circle (MapFiber (mk n)))).comp continuous_fst).prodMk
    ((continuous_snd.smul (hv.comp continuous_fst)).congr fun x ↦
      (coe_hopfLineEquivTautological_mk x.1.snd x.2).symm)

variable (n) in
/-- *The first Chern class of the Hopf line is that of the tautological line*:
$`c_1(S^{2n+1} \times_{U(1)} \mathbb{C}) = c_1(O(-1))`, the first Chern class of the tautological
line bundle of $`\operatorname{Gr}_1(\mathbb{C}^{n+1})` pulled back along
$`\mathrm{CP}^n \simeq_{t} \operatorname{Gr}_1(\mathbb{C}^{n+1})`. -/
theorem hopfLineFirstChernClass_eq_tautological :
    hopfLineFirstChernClass n =
      TopCat.singularCohomologyMap (TopCat.ofHom (homeomorphFiniteGrassmannian n).toContinuousMap) 2
        (lineFirstChernClass (Fin 1 → ℂ) (finiteGrassmannian.Tautological ℂ 1 (n + 1))
          (finrank_fin_fun ℂ)) := by
  rw [hopfLineFirstChernClass_def, lineFirstChernClass_def, lineFirstChernClass_def]
  exact complexEulerClass_eq_singularCohomologyMap_of_fiberwise _ _
    (continuous_hopfLineEquivTautological n)

/-- *The pulled back Hopf-line class is a tautological class*: the pullback of the first Chern class
of the Hopf line along a map {lean}`f` to $`\mathrm{CP}^n` is the pullback of $`c_1(O(-1))` along
{lean}`f` followed by $`\mathrm{CP}^n \simeq_{t} \operatorname{Gr}_1(\mathbb{C}^{n+1})`. -/
theorem singularCohomologyMap_hopfLineFirstChernClass {X : Type} [TopologicalSpace X]
    (f : C(X, ComplexProjectiveSpace n)) :
    TopCat.singularCohomologyMap (TopCat.ofHom f) 2 (hopfLineFirstChernClass n) =
      TopCat.singularCohomologyMap
        (TopCat.ofHom ((homeomorphFiniteGrassmannian n).toContinuousMap.comp f)) 2
        (lineFirstChernClass (Fin 1 → ℂ) (finiteGrassmannian.Tautological ℂ 1 (n + 1))
          (finrank_fin_fun ℂ)) := by
  rw [hopfLineFirstChernClass_eq_tautological, ← CategoryTheory.ConcreteCategory.comp_apply,
    ← TopCat.singularCohomologyMap_comp, TopCat.ofHom_comp]

/-! ### The lines of the characters of a torus -/

variable {ι : Type} [Finite ι]

/-- *The line of a coordinate character is a tautological line.* On the finite torus model
$`(S^{2n+1})^{\iota} \to (\mathrm{CP}^n)^{\iota}`, the line of the coordinate character
$`t \mapsto t_i` has the first Chern class of $`p_i^* O(-1)`, the tautological line bundle of
$`\operatorname{Gr}_1(\mathbb{C}^{n+1})` pulled back along the {lean}`i`-th projection followed by
$`\mathrm{CP}^n \simeq_{t} \operatorname{Gr}_1(\mathbb{C}^{n+1})`. -/
theorem characterFirstChernClass_torusModel_torusCoordinate_eq_tautological (i : ι) :
    PrincipalBundle.characterFirstChernClass (MapFiber (torusModelProj ι n)) (torusCoordinate i) =
      TopCat.singularCohomologyMap
        (TopCat.ofHom ((homeomorphFiniteGrassmannian n).toContinuousMap.comp
          (ContinuousMap.eval (X := fun _ : ι ↦ ComplexProjectiveSpace n) i))) 2
        (lineFirstChernClass (Fin 1 → ℂ) (finiteGrassmannian.Tautological ℂ 1 (n + 1))
          (finrank_fin_fun ℂ)) := by
  rw [characterFirstChernClass_torusModel_torusCoordinate,
    singularCohomologyMap_hopfLineFirstChernClass]

/-- *The line of a dual coordinate character.* On the finite torus model
$`(S^{2n+1})^{\iota} \to (\mathrm{CP}^n)^{\iota}`, the line of the character $`t \mapsto t_i^{-1}`
has class $`-p_i^* c_1(O(-1))`. -/
theorem characterFirstChernClass_torusModel_inv_torusCoordinate_eq_tautological (i : ι) :
    PrincipalBundle.characterFirstChernClass (MapFiber (torusModelProj ι n))
        (torusCoordinate i)⁻¹ =
      -TopCat.singularCohomologyMap
        (TopCat.ofHom ((homeomorphFiniteGrassmannian n).toContinuousMap.comp
          (ContinuousMap.eval (X := fun _ : ι ↦ ComplexProjectiveSpace n) i))) 2
        (lineFirstChernClass (Fin 1 → ℂ) (finiteGrassmannian.Tautological ℂ 1 (n + 1))
          (finrank_fin_fun ℂ)) := by
  rw [PrincipalBundle.characterFirstChernClass_inv,
    characterFirstChernClass_torusModel_torusCoordinate_eq_tautological]

/-- *The line of a weight in tautological classes.* On the finite torus model
$`(S^{2n+1})^{\iota} \to (\mathrm{CP}^n)^{\iota}`, the line of the character
$`t \mapsto \prod_i t_i^{a_i}` of weight $`a \in \mathbb{Z}^{\iota}` has class
$`\sum_i a_i p_i^* c_1(O(-1))`. -/
theorem characterFirstChernClass_torusModel_prod_zpow_eq_tautological [Fintype ι] (a : ι → ℤ) :
    PrincipalBundle.characterFirstChernClass (MapFiber (torusModelProj ι n))
        (∏ i, torusCoordinate i ^ a i) =
      ∑ i, a i • TopCat.singularCohomologyMap
        (TopCat.ofHom ((homeomorphFiniteGrassmannian n).toContinuousMap.comp
          (ContinuousMap.eval (X := fun _ : ι ↦ ComplexProjectiveSpace n) i))) 2
        (lineFirstChernClass (Fin 1 → ℂ) (finiteGrassmannian.Tautological ℂ 1 (n + 1))
          (finrank_fin_fun ℂ)) := by
  simp_rw [characterFirstChernClass_torusModel_prod_zpow,
    singularCohomologyMap_hopfLineFirstChernClass]

end TauCeti.ComplexProjectiveSpace
