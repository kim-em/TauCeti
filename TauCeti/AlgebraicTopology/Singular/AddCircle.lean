/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Covering.FundamentalGroupCircle
public import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.One.Naturality
public import TauCeti.AlgebraicTopology.SimplicialSet.Homology.One
public import TauCeti.AlgebraicTopology.Singular.Homotopy.Invariance
public import TauCeti.AlgebraicTopology.Singular.ModuleChains.HomologyCross
public import TauCeti.Topology.Homotopy.Homotopic.Translation
public import TauCeti.Topology.Instances.AddCircle.Cover
public import TauCeti.Topology.Instances.AddCircle.Loops
import Mathlib.Analysis.Convex.PathConnected
import TauCeti.Topology.Homotopy.GenLoop.Homeomorph
import TauCeti.Topology.MappingSpace.FreeLoop
import scripts.DocRoles

set_option doc.verso true

/-!
# The integral class of a positive circuit of an additive circle

The loop $`t \mapsto [t \cdot p]` defines {forward_lean}`AddCircle.fundamentalClass p` in the first
integral singular homology of $`\mathbb{R} / p\mathbb{Z}`. For every period $`p`, a loop winding
$`n` times represents $`n` times this class. Reduction from a circle of length $`k \cdot p` to one
of length $`p` therefore multiplies the circuit class by $`k`. This keeps track of traversal
multiplicity when closed curves are parametrized by circles of different lengths. Likewise, the map
$`\theta \mapsto n \cdot \theta` of a circle multiplies the circuit class by $`n`, so negation
reverses it, and the rescaling homeomorphism between circles of nonzero periods $`p` and $`q` sends
one circuit class to the other. Rotations of a circle are homotopic to the identity, so they act
trivially on its singular homology; in particular the circuit class does not depend on the starting
point of the circuit.

For $`p > 0` the circuit class generates
$`H_1(\mathbb{R} / p\mathbb{Z}; \mathbb{Z}) \cong \mathbb{Z}`: the Hurewicz map and the winding
number of loops give an equivalence {forward}`AddCircle.firstHomologyAddEquiv` for the period $`p`
sending the circuit class to $`1`, so every class is its winding number times the circuit class
({forward}`AddCircle.eq_firstHomologyAddEquiv_zsmul_fundamentalClass`), and every surjective
additive map $`H_1(\mathbb{R} / p\mathbb{Z}; \mathbb{Z}) \to \mathbb{Z}` sends it to $`\pm1`
({forward}`AddCircle.isUnit_apply_fundamentalClass`). Conversely, every class of
$`H_1(Y; \mathbb{Z})` of a path-connected space $`Y` is the image
$`\gamma_*[\mathbb{R} / \mathbb{Z}]` of the circuit class under a loop
$`\gamma : \mathbb{R} / \mathbb{Z} \to Y`
({forward}`TauCeti.exists_singularHomologyMap_fundamentalClass_eq`): by the Hurewicz theorem it is
the class of a based loop, which closes up to a map out of the circle, and a circle map tracing a
based loop carries the class of that loop
({forward}`TauCeti.singularHomologyMap_fundamentalClass_eq_of_apply_eq`).

We use Mathlib's {name}`AddCircle.zsmulLoop` and winding-number isomorphism, and the degree-one
Hurewicz map. The homological convention is the class of the loop itself. The ordered cross product
of two circuit classes gives the class of a product of period quotients; for positive periods this
is the positively oriented parameter torus. Reversing its first circle negates it
({forward}`TauCeti.singularHomologyMap_prodMap_neg_addCircleProdFundamentalClass`), and so does
reversing its second circle
({forward}`TauCeti.singularHomologyMap_prodMap_id_neg_addCircleProdFundamentalClass`). Swapping the
two circles negates it too, by the graded commutativity of the cross product
({forward}`TauCeti.singularHomologyMap_prodSwap_addCircleProdFundamentalClass`), so the quarter turn
$`(\theta, \eta) \mapsto (\eta, -\theta)`, of Jacobian determinant $`+1`, preserves it
({forward}`TauCeti.singularHomologyMap_prodSwap_comp_prodMap_neg_addCircleProdFundamentalClass`).
The homology class sees the sign of the determinant of a coordinate change, as a de Rham integral
over the torus does.

The circuit class is the class of the singular $`1`-simplex of the circuit
({forward}`AddCircle.circuitSimplex`, {forward}`AddCircle.fundamentalClass_eq_homologyπ`,
{forward}`AddCircle.ιHomology₁_circuitSimplex`). The class of the parameter torus
$`\mathbb{R} / p\mathbb{Z} \times \mathbb{R} / q\mathbb{Z}` is therefore the class of the shuffle
product of the two circuit simplices
({forward}`TauCeti.addCircleProdFundamentalClass_eq_homologyπ`), the difference of the two singular
$`2`-simplices which, in the coordinates $`(y_0, y_1)` of the standard $`2`-simplex, are
$`y \mapsto ([(y_0 + y_1) p], [y_1 q])` and $`y \mapsto ([y_1 p], [(y_0 + y_1) q])`.

## References

* A. Hatcher, _Algebraic Topology_, Section 1.1 and Theorem 2A.1.
-/

public noncomputable section

open CategoryTheory TauCeti TauCeti.HurewiczOne Multiplicative
open scoped Simplicial

namespace AddCircle

variable (p : ℝ)

/-- The integral homology class of the circuit $`t \mapsto [t \cdot p]` of {lean}`AddCircle p`. For
$`p > 0` this follows the positive real time direction once around the circle. -/
def fundamentalClass : ((singularChains ℤ).obj (TopCat.of (AddCircle p))).homology 1 :=
  H₁AddEquivHomology ℤ _ (loopClass ℤ (X := TopCat.of (AddCircle p)) (zsmulLoop p 0 1))

/-- The circuit class is the Hurewicz class of the straight loop winding once. -/
theorem fundamentalClass_def :
    fundamentalClass p = H₁AddEquivHomology ℤ _
      (loopClass ℤ (X := TopCat.of (AddCircle p)) (zsmulLoop p 0 1)) := (rfl)

/-- The singular $`1`-simplex of the circuit $`t \mapsto [t \cdot p]` of {lean}`AddCircle p`. -/
def circuitSimplex : (TopCat.toSSet.obj (TopCat.of (AddCircle p))) _⦋1⦌ :=
  TopCat.simplex₁ (zsmulLoop p 0 1).toContinuousMap

/-- The circuit simplex is the singular $`1`-simplex of the circuit $`t \mapsto [t \cdot p]`. -/
theorem circuitSimplex_def :
    circuitSimplex p = TopCat.simplex₁ (zsmulLoop p 0 1).toContinuousMap := (rfl)

/-- The two faces of the circuit simplex agree: both are the base point of the circle. -/
theorem δ_zero_circuitSimplex_eq_δ_one :
    (TopCat.toSSet.obj (TopCat.of (AddCircle p))).δ 0 (circuitSimplex p) =
      (TopCat.toSSet.obj (TopCat.of (AddCircle p))).δ 1 (circuitSimplex p) := by
  rw [circuitSimplex_def, TopCat.δ_zero_simplex₁, TopCat.δ_one_simplex₁]
  simp

/-- The circuit simplex sends the point of the standard $`1`-simplex at parameter {lean}`t` of the
unit interval to $`[p t]`. -/
theorem toSSetObjEquiv_circuitSimplex_apply (t : Convexity.StdSimplex ℝ (Fin 2)) :
    (TopCat.of (AddCircle p)).toSSetObjEquiv _ (circuitSimplex p) t =
      ((p * (Convexity.StdSimplex.homeomorphI t : ℝ) : ℝ) : AddCircle p) := by
  rw [circuitSimplex_def, TopCat.toSSetObjEquiv_simplex₁, ContinuousMap.comp_apply,
    Path.coe_toContinuousMap, zsmulLoop_zero_apply_eq_coe, Int.cast_one, one_mul,
    Homeomorph.coe_toContinuousMap]

/-- The chain of the circuit simplex is a cycle: the circuit is a loop. -/
theorem singularChains_d_circuitSimplex :
    ((singularChains ℤ).obj (TopCat.of (AddCircle p))).d 1 0
      (simplexChain (circuitSimplex p) 1) = 0 := by
  rw [circuitSimplex_def, singularChains_d_simplexChain (n := 0), Fin.sum_univ_two,
    TopCat.δ_zero_simplex₁, TopCat.δ_one_simplex₁]
  simp

/-- The circuit class of {lean}`AddCircle p` is the class of any cycle lying over the chain of the
circuit simplex. -/
theorem fundamentalClass_eq_homologyπ
    (z : ((singularChains ℤ).obj (TopCat.of (AddCircle p))).cycles 1)
    (hz : ((singularChains ℤ).obj (TopCat.of (AddCircle p))).iCycles 1 z =
      simplexChain (circuitSimplex p) 1) :
    fundamentalClass p = ((singularChains ℤ).obj (TopCat.of (AddCircle p))).homologyπ 1 z :=
  H₁AddEquivHomology_loopClass _ z hz

/-- The circuit class of {lean}`AddCircle p` is the class {name}`SSet.ιHomology₁` of the circuit
simplex, whose two faces are the base point. -/
theorem ιHomology₁_circuitSimplex :
    (SSet.ιHomology₁ (ModuleCat.of ℤ ℤ) _ (circuitSimplex p)
        (δ_zero_circuitSimplex_eq_δ_one p)).hom 1 =
      fundamentalClass p := by
  rw [SSet.ιHomology₁_def]
  refine (fundamentalClass_eq_homologyπ p _ ?_).symm
  exact congr($(HomologicalComplex.liftCycles_i
    ((TopCat.toSSet.obj (TopCat.of (AddCircle p))).chainComplex (ModuleCat.of ℤ ℤ))
    ((TopCat.toSSet.obj (TopCat.of (AddCircle p))).ιChainComplex (circuitSimplex p)) 0
    (by simp) _).hom 1)

/-- Winding $`a + b` times around a circle is homologous to winding {lean}`a` times and then
{lean}`b` times: in the universal cover the two paths have the same endpoints. -/
theorem loopClass_zsmulLoop_add (a b : ℤ) :
    loopClass ℤ (X := TopCat.of (AddCircle p)) (zsmulLoop p 0 (a + b)) =
      loopClass ℤ (X := TopCat.of (AddCircle p)) (zsmulLoop p 0 a) +
        loopClass ℤ (X := TopCat.of (AddCircle p)) (zsmulLoop p 0 b) := by
  rw [← loopClass_trans, loopClass_eq_iff]
  let y : ℝ := ((a + b : ℤ) : ℝ) * p
  let L : Path (0 : ℝ) y := (Path.segment 0 ((a : ℝ) * p)).trans (Path.segment ((a : ℝ) * p) y)
  let π : C(ℝ, AddCircle p) := ⟨(↑), by fun_prop⟩
  have hhom : Path.Homotopic ((Path.segment 0 y).map π.continuous)
      (L.map π.continuous) :=
    (SimplyConnectedSpace.paths_homotopic (Path.segment 0 y) L).map π
  have h1 : (zsmulLoop p 0 (a + b)).toContinuousMap =
      ((Path.segment 0 y).map π.continuous).toContinuousMap := by
    refine ContinuousMap.ext fun t ↦ ?_
    simp only [Path.coe_toContinuousMap, Path.map_coe, Function.comp_apply,
      zsmulLoop_zero_apply_eq_coe, π, Path.segment_apply, AffineMap.lineMap_apply_module,
      smul_eq_mul, ContinuousMap.coe_mk, y]
    congr 1
    ring
  have h2 : ((zsmulLoop p 0 a).trans (zsmulLoop p 0 b)).toContinuousMap =
      (L.map π.continuous).toContinuousMap := by
    refine ContinuousMap.ext fun t ↦ ?_
    simp only [Path.coe_toContinuousMap, Path.map_coe, Function.comp_apply, Path.trans_apply, L]
    have hap : ((a * p : ℝ) : AddCircle p) = 0 := by
      rw [← zsmul_eq_mul, coe_zsmul, coe_period, smul_zero]
    split_ifs with ht
    · simp only [zsmulLoop_zero_apply_eq_coe, π, Path.segment_apply,
        AffineMap.lineMap_apply_module, smul_eq_mul, ContinuousMap.coe_mk]
      congr 1
      ring
    · simp only [zsmulLoop_zero_apply_eq_coe, π, Path.segment_apply,
        AffineMap.lineMap_apply_module, smul_eq_mul, ContinuousMap.coe_mk]
      have : (1 - (2 * (t : ℝ) - 1)) * ((a : ℝ) * p) + (2 * (t : ℝ) - 1) * y =
          (a : ℝ) * p + (b : ℝ) * p * (2 * (t : ℝ) - 1) := by
        simp only [y]
        push_cast
        ring
      rw [this, coe_add, hap, zero_add]
  rw [h1, h2]
  exact pathChain_sub_mem_boundaries₁_of_homotopy ℤ hhom.some

/-- Winding {lean}`n` times around a circle of any length multiplies the class of the loop winding
once by {lean}`n`. -/
theorem loopClass_zsmulLoop (n : ℤ) :
    loopClass ℤ (X := TopCat.of (AddCircle p)) (zsmulLoop p 0 n) =
      n • loopClass ℤ (X := TopCat.of (AddCircle p)) (zsmulLoop p 0 1) := by
  induction n using Int.induction_on with
  | zero =>
    rw [zero_zsmul, ← loopClass_refl ℤ (X := TopCat.of (AddCircle p)) ((0 : ℝ) : AddCircle p)]
    exact loopClass_eq_of_apply_eq _ _ fun t ↦ by rw [zsmulLoop_apply]; simp
  | succ i ih => rw [loopClass_zsmulLoop_add, ih, add_zsmul, one_zsmul]
  | pred i ih =>
    have := loopClass_zsmulLoop_add (p := p) (-(i : ℤ) - 1) 1
    rw [sub_add_cancel, ih] at this
    rw [sub_zsmul, one_zsmul]
    exact (eq_sub_of_add_eq this.symm).trans (sub_eq_add_neg _ _)

/-- Winding {lean}`n` times around a circle multiplies its circuit class by {lean}`n`.
Negative windings reverse orientation. -/
@[simp↓]
theorem H₁AddEquivHomology_loopClass_zsmulLoop (n : ℤ) :
    H₁AddEquivHomology ℤ _ (loopClass ℤ (X := TopCat.of (AddCircle p)) (zsmulLoop p 0 n)) =
      n • fundamentalClass p := by
  rw [loopClass_zsmulLoop, map_zsmul, fundamentalClass_def]

variable {p} {q : ℝ} (h : p ∈ AddSubgroup.zmultiples q)

/-- A reduction map from a circle of length $`p = k \cdot q` to the circle of
length {lean}`q` sends one circuit to {lean}`k` circuits. -/
theorem singularHomologyMap_coverMap_fundamentalClass (k : ℤ)
    (hp : p = k * q) :
    ContinuousMap.singularHomologyMap ℤ 1 ⟨coverMap h, continuous_coverMap h⟩
      (fundamentalClass p) = k • fundamentalClass q := by
  rw [fundamentalClass_def, homologyMap_H₁AddEquivHomology_loopClass]
  have heq : loopClass ℤ (X := TopCat.of (AddCircle q)) ((zsmulLoop p 0 1).map
      (continuous_coverMap h)) =
      loopClass ℤ (X := TopCat.of (AddCircle q)) (zsmulLoop q 0 k) := by
    apply loopClass_eq_of_apply_eq
    intro t
    simp only [Path.map_coe, Function.comp_apply]
    rw [zsmulLoop_apply p 0 1, zsmulLoop_apply q 0 k]
    simp only [one_zsmul, coverMap_coe, coe_zero, add_zero, ← coe_zsmul,
      zsmul_eq_mul, hp]
    congr 1
    ring
  rw [heq, loopClass_zsmulLoop, map_zsmul, fundamentalClass_def]

/-- *Rotations act trivially on the singular homology of a circle*: the rotation
$`\theta \mapsto \theta + a` is homotopic to the identity, since {lean}`AddCircle p` is path
connected. -/
@[simp]
theorem singularHomologyMap_addRight (R : Type) [Ring R] (n : ℕ) (a : AddCircle p)
    (z : ((singularChains R).obj (TopCat.of (AddCircle p))).homology n) :
    ContinuousMap.singularHomologyMap R n (ContinuousMap.addRight a) z = z := by
  rw [← ContinuousMap.singularHomologyMap_eq_of_homotopic R n
    (PathConnectedSpace.joined 0 a).homotopic_id_addRight, ContinuousMap.singularHomologyMap_id]

/-- The map $`\theta \mapsto n \cdot \theta` of a circle multiplies its circuit class by {lean}`n`.
-/
@[simp]
theorem singularHomologyMap_zsmul_fundamentalClass (n : ℤ) :
    ContinuousMap.singularHomologyMap ℤ 1 ⟨fun θ : AddCircle p ↦ n • θ, continuous_zsmul n⟩
      (fundamentalClass p) = n • fundamentalClass p := by
  rw [← H₁AddEquivHomology_loopClass_zsmulLoop, fundamentalClass_def,
    ContinuousMap.singularHomologyMap_loopClass]
  congr 1
  apply loopClass_eq_of_apply_eq
  intro t
  rw [Path.map_coe, Function.comp_apply, zsmulLoop_apply, zsmulLoop_apply]
  simp

/-- Negation of a circle reverses its circuit class. -/
@[simp]
theorem singularHomologyMap_neg_fundamentalClass :
    ContinuousMap.singularHomologyMap ℤ 1 (Homeomorph.neg (AddCircle p)).toContinuousMap
      (fundamentalClass p) = -fundamentalClass p := by
  have h : (Homeomorph.neg (AddCircle p)).toContinuousMap =
      ⟨fun θ ↦ (-1 : ℤ) • θ, continuous_zsmul (-1)⟩ :=
    ContinuousMap.ext fun θ ↦ (neg_one_zsmul θ).symm
  rw [h, singularHomologyMap_zsmul_fundamentalClass, neg_one_zsmul]

/-- The rescaling homeomorphism $`\mathbb{R} / p\mathbb{Z} \simeq \mathbb{R} / q\mathbb{Z}`,
$`[t] \mapsto [t q / p]`, sends the circuit class of {lean}`AddCircle p` to that of
{lean}`AddCircle q`. -/
@[simp]
theorem singularHomologyMap_homeomorphAddCircle_fundamentalClass (hp : p ≠ 0) (hq : q ≠ 0) :
    ContinuousMap.singularHomologyMap ℤ 1 (homeomorphAddCircle p q hp hq).toContinuousMap
      (fundamentalClass p) = fundamentalClass q := by
  rw [fundamentalClass_def, ContinuousMap.singularHomologyMap_loopClass, fundamentalClass_def]
  congr 1
  apply loopClass_eq_of_apply_eq
  intro t
  rw [Path.map_coe, Function.comp_apply, zsmulLoop_apply, zsmulLoop_apply]
  simp only [one_zsmul, coe_zero, add_zero, Homeomorph.coe_toContinuousMap,
    homeomorphAddCircle_apply_mk]
  congr 1
  field_simp

section WindingNumber

variable (p) [Fact (0 < p)]

/-- *The winding number on the first homology of a circle*: for $`p > 0`, the Hurewicz map and the
winding number of loops identify $`H_1(\mathbb{R} / p\mathbb{Z}; \mathbb{Z})` with $`\mathbb{Z}`. -/
def firstHomologyAddEquiv : ((singularChains ℤ).obj (TopCat.of (AddCircle p))).homology 1 ≃+ ℤ :=
  (hurewiczHomologyAddEquiv (X := TopCat.of (AddCircle p)) ((0 : ℝ) : AddCircle p)
      (.refl ℤ)).symm.trans
    (MulEquiv.toAdditiveLeft
      ((windingNumberIso ((0 : ℝ) : AddCircle p)).abelianizationCongr.trans
        Group.Abelianization.equivOfComm.symm))

/-- The circuit class has winding number one. -/
@[simp]
theorem firstHomologyAddEquiv_fundamentalClass :
    firstHomologyAddEquiv p (fundamentalClass p) = 1 := by
  rw [firstHomologyAddEquiv, AddEquiv.trans_apply, fundamentalClass_def,
    ← hurewiczHomologyAddEquiv_ofMul_of_mk, AddEquiv.symm_apply_apply]
  exact windingNumber_zsmulLoop 0 1

/-- The class of winding number {lean}`n` is {lean}`n` times the circuit class. -/
@[simp]
theorem firstHomologyAddEquiv_symm_apply (n : ℤ) :
    (firstHomologyAddEquiv p).symm n = n • fundamentalClass p := by
  rw [AddEquiv.symm_apply_eq, map_zsmul, firstHomologyAddEquiv_fundamentalClass, smul_eq_mul,
    mul_one]

/-- *The circuit class generates the first homology of a circle*: every class of
$`H_1(\mathbb{R} / p\mathbb{Z}; \mathbb{Z})` is the multiple of the circuit class by its winding
number. -/
theorem eq_firstHomologyAddEquiv_zsmul_fundamentalClass
    (c : ((singularChains ℤ).obj (TopCat.of (AddCircle p))).homology 1) :
    c = firstHomologyAddEquiv p c • fundamentalClass p := by
  rw [← firstHomologyAddEquiv_symm_apply, AddEquiv.symm_apply_apply]

/-- *A surjective additive map $`H_1(\mathbb{R} / p\mathbb{Z}; \mathbb{Z}) \to \mathbb{Z}` sends the
circuit class to $`\pm1`*: the circuit class generates, so its image generates $`\mathbb{Z}`. -/
theorem isUnit_apply_fundamentalClass {F : Type*}
    [FunLike F (((singularChains ℤ).obj (TopCat.of (AddCircle p))).homology 1) ℤ]
    [AddMonoidHomClass F (((singularChains ℤ).obj (TopCat.of (AddCircle p))).homology 1) ℤ]
    (f : F) (hf : Function.Surjective f) : IsUnit (f (fundamentalClass p)) := by
  obtain ⟨c, hc⟩ := hf 1
  rw [eq_firstHomologyAddEquiv_zsmul_fundamentalClass p c, map_zsmul, smul_eq_mul] at hc
  exact IsUnit.of_mul_eq_one_right _ hc

end WindingNumber

end AddCircle

namespace TauCeti

/-- The cross product of the circuit classes of {lean}`AddCircle p` and {lean}`AddCircle q`, in that
order. For positive periods this is the class of the positively oriented parameter torus. -/
def addCircleProdFundamentalClass (p q : ℝ) :
    ((singularChains ℤ).obj (TopCat.of (AddCircle p × AddCircle q))).homology 2 :=
  TopCat.singularHomologyCrossBilinear ℤ (TopCat.of (AddCircle p)) (TopCat.of (AddCircle q))
    1 1 2 rfl (AddCircle.fundamentalClass p) (AddCircle.fundamentalClass q)

/-- The class of the parameter torus is the ordered cross product of its circuit classes. -/
theorem addCircleProdFundamentalClass_def (p q : ℝ) :
    addCircleProdFundamentalClass p q =
      TopCat.singularHomologyCrossBilinear ℤ (TopCat.of (AddCircle p)) (TopCat.of (AddCircle q))
        1 1 2 rfl (AddCircle.fundamentalClass p) (AddCircle.fundamentalClass q) := (rfl)

/-- *Reversing the first circle of the parameter torus negates its class*: the map
$`(\theta, \eta) \mapsto (-\theta, \eta)` of {lean}`AddCircle p × AddCircle q` sends the class of
the parameter torus to its negative. -/
@[simp]
theorem singularHomologyMap_prodMap_neg_addCircleProdFundamentalClass (p q : ℝ) :
    ContinuousMap.singularHomologyMap ℤ 2
        ((Homeomorph.neg (AddCircle p)).toContinuousMap.prodMap
          (ContinuousMap.id (AddCircle q)))
        (addCircleProdFundamentalClass p q) = -addCircleProdFundamentalClass p q := by
  have h := TopCat.singularHomologyCrossBilinear_naturality ℤ
    (TopCat.ofHom (Homeomorph.neg (AddCircle p)).toContinuousMap)
    (𝟙 (TopCat.of (AddCircle q))) 1 1 2
    rfl (AddCircle.fundamentalClass p) (AddCircle.fundamentalClass q)
  rw [TopCat.hom_ofHom, TopCat.hom_id, AddCircle.singularHomologyMap_neg_fundamentalClass,
    ContinuousMap.singularHomologyMap_id, map_neg, LinearMap.neg_apply] at h
  rw [addCircleProdFundamentalClass_def, h]

/-- *Reversing the second circle of the parameter torus negates its class*: the map
$`(\theta, \eta) \mapsto (\theta, -\eta)` of {lean}`AddCircle p × AddCircle q` sends the class of
the parameter torus to its negative. -/
@[simp]
theorem singularHomologyMap_prodMap_id_neg_addCircleProdFundamentalClass (p q : ℝ) :
    ContinuousMap.singularHomologyMap ℤ 2
        ((ContinuousMap.id (AddCircle p)).prodMap
          (Homeomorph.neg (AddCircle q)).toContinuousMap)
        (addCircleProdFundamentalClass p q) = -addCircleProdFundamentalClass p q := by
  rw [addCircleProdFundamentalClass_def, TopCat.singularHomologyCrossBilinear_naturality_right,
    AddCircle.singularHomologyMap_neg_fundamentalClass, map_neg]

/-- *Winding the second circle of the parameter torus {lean}`n` times multiplies its class by
{lean}`n`*: the map $`(\theta, \eta) \mapsto (\theta, n \cdot \eta)` of
{lean}`AddCircle p × AddCircle q` sends the class of the parameter torus to {lean}`n` times itself.
-/
@[simp]
theorem singularHomologyMap_prodMap_id_zsmul_addCircleProdFundamentalClass (p q : ℝ) (n : ℤ) :
    ContinuousMap.singularHomologyMap ℤ 2
        ((ContinuousMap.id (AddCircle p)).prodMap
          ⟨fun η : AddCircle q ↦ n • η, continuous_zsmul n⟩)
        (addCircleProdFundamentalClass p q) = n • addCircleProdFundamentalClass p q := by
  rw [addCircleProdFundamentalClass_def, TopCat.singularHomologyCrossBilinear_naturality_right,
    AddCircle.singularHomologyMap_zsmul_fundamentalClass, map_zsmul]

/-- *Swapping the circles of the parameter torus negates its class*: the swap
{lean}`AddCircle p × AddCircle q → AddCircle q × AddCircle p` sends the class of the parameter torus
of $`(p, q)` to minus that of $`(q, p)`, the sign $`(-1)^{1 \cdot 1}` of graded commutativity. -/
@[simp]
theorem singularHomologyMap_prodSwap_addCircleProdFundamentalClass (p q : ℝ) :
    ContinuousMap.singularHomologyMap ℤ 2
        (ContinuousMap.prodSwap : C(AddCircle p × AddCircle q, AddCircle q × AddCircle p))
        (addCircleProdFundamentalClass p q) = -addCircleProdFundamentalClass q p := by
  rw [addCircleProdFundamentalClass_def,
    TopCat.singularHomologyMap_prodSwap_singularHomologyCrossBilinear,
    addCircleProdFundamentalClass_def]
  simp

/-- *The quarter turn of the parameter torus preserves its class*: the map
$`(\theta, \eta) \mapsto (\eta, -\theta)` from {lean}`AddCircle p × AddCircle q` to
{lean}`AddCircle q × AddCircle p`, of Jacobian determinant $`+1`, sends the class of the parameter
torus of $`(p, q)` to that of $`(q, p)`. Reversing the first circle and swapping the circles each
negate the class. -/
theorem singularHomologyMap_prodSwap_comp_prodMap_neg_addCircleProdFundamentalClass (p q : ℝ) :
    ContinuousMap.singularHomologyMap ℤ 2
        ((ContinuousMap.prodSwap : C(AddCircle p × AddCircle q, AddCircle q × AddCircle p)).comp
          ((Homeomorph.neg (AddCircle p)).toContinuousMap.prodMap
            (ContinuousMap.id (AddCircle q))))
        (addCircleProdFundamentalClass p q) = addCircleProdFundamentalClass q p := by
  rw [ContinuousMap.singularHomologyMap_comp,
    singularHomologyMap_prodMap_neg_addCircleProdFundamentalClass, map_neg,
    singularHomologyMap_prodSwap_addCircleProdFundamentalClass, neg_neg]

/-- The shuffle product of the circuit simplices of {lean}`AddCircle p` and {lean}`AddCircle q` is a
cycle of the torus {lean}`AddCircle p × AddCircle q`. -/
theorem singularChains_d_shuffleChainOneOne_circuitSimplex (p q : ℝ) :
    ((singularChains ℤ).obj (TopCat.of (AddCircle p × AddCircle q))).d 2 1
      (TopCat.shuffleChainOneOne (AddCircle.circuitSimplex p) (AddCircle.circuitSimplex q)) = 0 :=
  TopCat.singularChains_d_shuffleChainOneOne (AddCircle.singularChains_d_circuitSimplex p)
    (AddCircle.singularChains_d_circuitSimplex q)

/-- *The class of the parameter torus is the class of the shuffled circuits.* Any cycle of
{lean}`AddCircle p × AddCircle q` lying over the shuffle product of the circuit simplices of the two
circles represents the cross product of their circuit classes. -/
theorem addCircleProdFundamentalClass_eq_homologyπ (p q : ℝ)
    (c : ((singularChains ℤ).obj (TopCat.of (AddCircle p × AddCircle q))).cycles 2)
    (hc : ((singularChains ℤ).obj (TopCat.of (AddCircle p × AddCircle q))).iCycles 2 c =
      TopCat.shuffleChainOneOne (AddCircle.circuitSimplex p) (AddCircle.circuitSimplex q)) :
    addCircleProdFundamentalClass p q =
      ((singularChains ℤ).obj (TopCat.of (AddCircle p × AddCircle q))).homologyπ 2 c := by
  have hz := HomologicalComplex.iCycles_moduleCatCyclesMk (hm := ChainComplex.next_nat_succ 0)
    (hx := AddCircle.singularChains_d_circuitSimplex p)
  have hz' := HomologicalComplex.iCycles_moduleCatCyclesMk (hm := ChainComplex.next_nat_succ 0)
    (hx := AddCircle.singularChains_d_circuitSimplex q)
  rw [addCircleProdFundamentalClass_def, AddCircle.fundamentalClass_eq_homologyπ p _ hz,
    AddCircle.fundamentalClass_eq_homologyπ q _ hz']
  exact TopCat.singularHomologyCrossBilinear_homologyπ_one_one _ hz _ hz' c hc

section Loop

variable {Y : Type} [TopologicalSpace Y]

/-- *A circle tracing a based loop carries its class.* If a continuous map
$`g : \mathbb{R} / \mathbb{Z} \to Y` traces the loop {lean}`γ` at {lean}`y`, $`g [t] = \gamma t`,
then {lean}`g` sends the circuit class of $`\mathbb{R} / \mathbb{Z}` to the class of {lean}`γ` in
$`H_1(Y; \mathbb{Z})`. -/
theorem singularHomologyMap_fundamentalClass_eq_of_apply_eq {y : Y} (γ : Path y y)
    (g : C(UnitAddCircle, Y)) (hg : ∀ t : unitInterval, g (t : ℝ) = γ t) :
    ContinuousMap.singularHomologyMap ℤ 1 g (AddCircle.fundamentalClass 1) =
      H₁AddEquivHomology ℤ (TopCat.of Y) (loopClass ℤ γ) := by
  rw [AddCircle.fundamentalClass_def, ContinuousMap.singularHomologyMap_loopClass]
  refine congrArg _ (loopClass_eq_of_apply_eq _ _ fun t ↦ ?_)
  -- At time `t` the circuit loop is at `[t]`, which `g` sends to `γ t`.
  rw [Path.map_coe, Function.comp_apply, AddCircle.zsmulLoop_zero_apply_eq_coe]
  simpa using hg t

variable [PathConnectedSpace Y]

/-- *Classes of {name}`H₁` are carried by loops.* For a path-connected space {lean}`Y`, every class
$`c \in H_1(Y; \mathbb{Z})` is the image $`\gamma_*[S^1]` of the circuit class of
$`\mathbb{R} / \mathbb{Z}` under a continuous loop $`\gamma : \mathbb{R} / \mathbb{Z} \to Y`. -/
theorem exists_singularHomologyMap_fundamentalClass_eq
    (c : ((singularChains ℤ).obj (TopCat.of Y)).homology 1) :
    ∃ γ : C(UnitAddCircle, Y),
      ContinuousMap.singularHomologyMap ℤ 1 γ (AddCircle.fundamentalClass 1) = c := by
  obtain ⟨y⟩ : Nonempty Y := inferInstance
  -- By the Hurewicz theorem, `c` is the class of a loop `γ` at `y`.
  obtain ⟨b, rfl⟩ :=
    (hurewiczHomologyAddEquiv (X := TopCat.of Y) y (RingEquiv.refl ℤ)).surjective c
  obtain ⟨a, rfl⟩ := Group.Abelianization.exists_eq_ofMul_of b
  obtain ⟨γ, hγ⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath a)
  have ha : a = FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) := by
    rw [hγ]
  -- The loop `γ` closes up to a map `g` out of `ℝ / ℤ`, which carries its class.
  obtain ⟨g, hg⟩ := GenLoop.exists_unitAddCircle_apply_eq
    ((genLoopEquivOfUnique (Fin 1)).symm γ)
  refine ⟨g, ?_⟩
  rw [ha, hurewiczHomologyAddEquiv_ofMul_of_mk]
  exact singularHomologyMap_fundamentalClass_eq_of_apply_eq γ g fun t ↦ by simpa using hg t

end Loop

end TauCeti
