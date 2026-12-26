/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.EuclideanLin
public import TauCeti.Analysis.Normed.Module.Ball.Action
public import TauCeti.Geometry.Sphere.LinearIsometry
public import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Block
public import TauCeti.Topology.Algebra.UnitaryGroup
public import TauCeti.Topology.ComplexProjectiveSpace.Basic
import TauCeti.Topology.Algebra.GroupAction.Transitive
import scripts.DocRoles

set_option doc.verso true

/-!
# Complex projective space as the homogeneous space $`U(n + 1) / (U(1) \times U(n))`

The unitary group $`U(n + 1)` =
{forward_lean (ns := TauCeti.ComplexProjectiveSpace)}`Matrix.unitaryGroup (Fin (n + 1)) ℂ` acts on
complex projective space $`CP^n` by $`A \cdot [x] = [A x]`
({forward}`TauCeti.ComplexProjectiveSpace.smul_mk`): a unitary matrix maps the unit sphere
$`S^{2n+1}` to itself and commutes with unit complex scalars, so it descends to the circle quotient.
The action is continuous, and it is transitive: linear isometries act transitively on the unit
sphere ({name}`LinearIsometryEquiv.isPretransitive_unitSphere`), and every linear isometry of
$`\mathbb{C}^{n+1}` is a unitary matrix ({name}`Matrix.UnitaryGroup.toLinearIsometryEquiv` is a
group isomorphism).

The stabilizer of the base point $`[e_0]` consists of the unitary matrices whose column $`0` is a
unit multiple of $`e_0`; these are exactly the block-diagonal matrices $`\operatorname{diag}(c, B)`
with $`c \in U(1)` and $`B \in U(n)`
({forward}`TauCeti.ComplexProjectiveSpace.range_prodBlockSucc_eq_stabilizer`, through
{name}`Matrix.UnitaryGroup.mem_range_prodBlockSucc_iff`). As $`U(n + 1)` is compact and $`CP^n` is
Hausdorff, the orbit map $`A \mapsto [A e_0]` induces a homeomorphism

$`U(n + 1) / (U(1) \times U(n)) \simeq_{t} CP^n`

({forward}`TauCeti.ComplexProjectiveSpace.unitaryQuotientHomeomorph`), equivariant for the left
actions of $`U(n + 1)`. This compares the circle-quotient model of $`CP^n` with its description as a
homogeneous space of the unitary group, with isotropy group $`U(1) \times U(n)` at $`[e_0]`.

## Main definitions

* {forward}`TauCeti.ComplexProjectiveSpace.instMulActionUnitaryGroup`: the action
  $`A \cdot [x] = [A x]`.
* {forward}`TauCeti.ComplexProjectiveSpace.basePoint`: the point $`[e_0]`.
* {forward}`TauCeti.ComplexProjectiveSpace.unitaryQuotientHomeomorph`: the homeomorphism
  $`U(n + 1) / (U(1) \times U(n)) \simeq_{t} CP^n`, $`[A] \mapsto [A e_0]`.

## Main results

* {forward}`TauCeti.ComplexProjectiveSpace.instContinuousSMulUnitaryGroup`,
  {forward}`TauCeti.ComplexProjectiveSpace.instIsPretransitiveUnitaryGroup`: the action is
  continuous and transitive.
* {forward}`TauCeti.ComplexProjectiveSpace.mem_stabilizer_basePoint_iff`: a unitary matrix fixes
  $`[e_0]` exactly when its column $`0` vanishes below the corner.
* {forward}`TauCeti.ComplexProjectiveSpace.range_prodBlockSucc_eq_stabilizer`: the stabilizer of
  $`[e_0]` is the block-diagonal subgroup $`U(1) \times U(n)`.
* {forward}`TauCeti.ComplexProjectiveSpace.unitaryQuotientHomeomorph_mk`,
  {forward}`TauCeti.ComplexProjectiveSpace.unitaryQuotientHomeomorph_smul`: the homeomorphism sends
  the coset of $`A` to $`A \cdot [e_0]` and is equivariant.

## References

* N. Steenrod, _The Topology of Fibre Bundles_, Princeton University Press, 1951, §7 (coset
  spaces of the classical groups).
-/

public section

noncomputable section

open Matrix Metric

namespace TauCeti

namespace ComplexProjectiveSpace

variable {n : ℕ}

/-- A unitary matrix acts on $`CP^n` by $`A \cdot [x] = [A x]`. -/
instance instSMulUnitaryGroup : SMul (unitaryGroup (Fin (n + 1)) ℂ) (ComplexProjectiveSpace n) where
  smul A := ComplexProjectiveSpace.lift n
    (fun x ↦ mk n (UnitaryGroup.toLinearIsometryEquiv A • x)) fun c x ↦ by
      rw [smul_comm, mk_smul]

/-- A unitary matrix acts on $`CP^n` by acting on representatives in the unit sphere. -/
@[simp]
theorem smul_mk (A : unitaryGroup (Fin (n + 1)) ℂ)
    (x : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) :
    A • mk n x = mk n (UnitaryGroup.toLinearIsometryEquiv A • x) :=
  ComplexProjectiveSpace.lift_mk n _ _ x

/-- *The unitary group $`U(n + 1)` acts on $`CP^n`* by $`A \cdot [x] = [A x]`. -/
instance instMulActionUnitaryGroup :
    MulAction (unitaryGroup (Fin (n + 1)) ℂ) (ComplexProjectiveSpace n) where
  one_smul p := by
    induction p using ComplexProjectiveSpace.inductionOn with
    | h x => rw [smul_mk, map_one, one_smul]
  mul_smul A B p := by
    induction p using ComplexProjectiveSpace.inductionOn with
    | h x => rw [smul_mk, smul_mk, smul_mk, map_mul, mul_smul]

/-- The action of $`U(n + 1)` on $`CP^n` is continuous. -/
instance instContinuousSMulUnitaryGroup :
    ContinuousSMul (unitaryGroup (Fin (n + 1)) ℂ) (ComplexProjectiveSpace n) where
  continuous_smul := by
    -- `id × mk` is a quotient map, through which the action is the projection of the action on
    -- the unit sphere.
    have hq := ((IsOpenQuotientMap.id (X := unitaryGroup (Fin (n + 1)) ℂ)).prodMap
      (isOpenQuotientMap_mk n)).isQuotientMap
    rw [hq.continuous_iff]
    exact ((continuous_mk n).comp
      UnitaryGroup.continuous_toLinearIsometryEquiv_smul_unitSphere).congr fun p ↦
      (smul_mk p.1 p.2).symm

variable (n) in
/-- The *base point* $`[e_0]` of $`CP^n`, the complex line spanned by the first standard basis
vector. -/
def basePoint : ComplexProjectiveSpace n :=
  mk n ⟨EuclideanSpace.single 0 1, by simp⟩

variable (n) in
/-- The base point of $`CP^n` is the class of the first standard basis vector $`e_0`. -/
theorem basePoint_def : basePoint n = mk n ⟨EuclideanSpace.single 0 1, by simp⟩ :=
  (rfl)

/-- *The unitary group acts transitively on $`CP^n`*: every point is $`[A e_0]` for some unitary
$`A`, the matrix of a linear isometry carrying $`e_0` to a unit representative of the point. -/
instance instIsPretransitiveUnitaryGroup :
    MulAction.IsPretransitive (unitaryGroup (Fin (n + 1)) ℂ) (ComplexProjectiveSpace n) := by
  refine .of_orbit (x₀ := basePoint n) fun p ↦ ?_
  induction p using ComplexProjectiveSpace.inductionOn with
  | h x =>
    -- Linear isometries act transitively on the unit sphere, and each is a unitary matrix.
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq
      (EuclideanSpace ℂ (Fin (n + 1)) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (n + 1)))
      ⟨EuclideanSpace.single 0 1, by simp⟩ x
    obtain ⟨A, rfl⟩ := UnitaryGroup.toLinearIsometryEquiv.surjective g
    exact ⟨A, by rw [basePoint_def, smul_mk, hg]⟩

/-- *The stabilizer of $`[e_0]`*: a unitary matrix fixes the base point of $`CP^n` exactly when its
column $`0` vanishes below the corner, that is, when it maps $`e_0` to a multiple of $`e_0`. -/
theorem mem_stabilizer_basePoint_iff {A : unitaryGroup (Fin (n + 1)) ℂ} :
    A ∈ MulAction.stabilizer (unitaryGroup (Fin (n + 1)) ℂ) (basePoint n) ↔
      ∀ i : Fin n, (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) i.succ 0 = 0 := by
  rw [MulAction.mem_stabilizer_iff, basePoint_def, smul_mk, mk_eq_mk_iff]
  constructor
  · rintro ⟨c, hc⟩ i
    have h := congrArg (fun v : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 ↦
      (v : EuclideanSpace ℂ (Fin (n + 1))) i.succ) hc
    simpa [UnitaryGroup.toLinearIsometryEquiv_single, Fin.succ_ne_zero, eq_comm] using h
  · intro hA
    -- The image of `e₀` is its column `0`, the multiple `A₀₀ • e₀`, and `A₀₀` is a unit scalar.
    obtain ⟨⟨c, B⟩, hcB⟩ := UnitaryGroup.mem_range_prodBlockSucc_iff.2 hA
    refine ⟨⟨c, by simp⟩, Subtype.ext ?_⟩
    simp only [Sphere.coe_sphere_smul, LinearIsometryEquiv.coe_smul_unitSphere,
      UnitaryGroup.toLinearIsometryEquiv_single]
    ext i
    refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp [← hcB, Fin.succ_ne_zero]

/-- *The stabilizer of $`[e_0]` is $`U(1) \times U(n)`*: it is the image of the block-diagonal
embedding $`(c, B) \mapsto \operatorname{diag}(c, B)` of $`U(1) \times U(n)` in $`U(n + 1)`. -/
theorem range_prodBlockSucc_eq_stabilizer :
    (UnitaryGroup.prodBlockSucc ℂ n).range =
      MulAction.stabilizer (unitaryGroup (Fin (n + 1)) ℂ) (basePoint n) := by
  ext A
  rw [UnitaryGroup.mem_range_prodBlockSucc_iff, mem_stabilizer_basePoint_iff]

/-- The orbit map $`A \mapsto A \cdot [e_0]` of $`U(n + 1)` on $`CP^n` is continuous. -/
private theorem continuous_smul_basePoint :
    Continuous fun A : unitaryGroup (Fin (n + 1)) ℂ ↦ A • basePoint n :=
  continuous_id.smul continuous_const

variable (n) in
/-- *Complex projective space is the homogeneous space $`U(n + 1) / (U(1) \times U(n))`*: the orbit
map $`A \mapsto [A e_0]` induces a homeomorphism from the quotient of the unitary group $`U(n + 1)`
by the block-diagonal subgroup $`U(1) \times U(n)` onto $`CP^n`. -/
def unitaryQuotientHomeomorph :
    unitaryGroup (Fin (n + 1)) ℂ ⧸ (UnitaryGroup.prodBlockSucc ℂ n).range ≃ₜ
      ComplexProjectiveSpace n :=
  (Homeomorph.Quotient.congrRight fun _ _ ↦ by rw [range_prodBlockSucc_eq_stabilizer]).trans
    (quotientStabilizerHomeomorph _ (basePoint n) continuous_smul_basePoint)

/-- The homeomorphism $`U(n + 1) / (U(1) \times U(n)) \simeq_{t} CP^n` sends the coset of {lean}`A`
to $`A \cdot [e_0]`. -/
@[simp]
theorem unitaryQuotientHomeomorph_mk (A : unitaryGroup (Fin (n + 1)) ℂ) :
    unitaryQuotientHomeomorph n (QuotientGroup.mk A) = A • basePoint n :=
  quotientStabilizerHomeomorph_mk _ (basePoint n) continuous_smul_basePoint A

/-- The homeomorphism $`U(n + 1) / (U(1) \times U(n)) \simeq_{t} CP^n` is equivariant for the left
actions of $`U(n + 1)`. -/
theorem unitaryQuotientHomeomorph_smul (A : unitaryGroup (Fin (n + 1)) ℂ)
    (q : unitaryGroup (Fin (n + 1)) ℂ ⧸ (UnitaryGroup.prodBlockSucc ℂ n).range) :
    unitaryQuotientHomeomorph n (A • q) = A • unitaryQuotientHomeomorph n q := by
  induction q using QuotientGroup.induction_on with
  | H B => rw [MulAction.Quotient.smul_mk, unitaryQuotientHomeomorph_mk,
      unitaryQuotientHomeomorph_mk, smul_eq_mul, mul_smul]

end ComplexProjectiveSpace

end TauCeti
