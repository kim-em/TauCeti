/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Quaternion.UnitaryMatrix
public import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.CornerBlock
public import TauCeti.Topology.QuaternionicProjectiveSpace.Basic
import TauCeti.Topology.Algebra.GroupAction.Transitive
import scripts.DocRoles

set_option doc.verso true

/-!
# Quaternionic projective space as the homogeneous space
$`\operatorname{Sp}(n + 1) / (\operatorname{Sp}(1) \times \operatorname{Sp}(n))`

The compact symplectic group $`\operatorname{Sp}(n + 1)` $`=`
{forward_lean}`unitary (Matrix (Fin (n + 1)) (Fin (n + 1)) (Quaternion ℝ))` acts on quaternionic
projective space $`\mathrm{HP}^n` by $`A \cdot [x] = [A x]`
({forward}`TauCeti.QuaternionicProjectiveSpace.smul_mk`): a quaternionic unitary matrix maps the
unit sphere $`S^{4n+3}` of $`\mathbb{H}^{n+1}` to itself and commutes with unit quaternions acting
on the right, so it descends to the quotient by right multiplication. The action is continuous, and
it is transitive, because $`\operatorname{Sp}(n + 1)` already acts transitively on the unit sphere
({name}`TauCeti.instIsPretransitiveUnitaryMatrixQuaternionSphere`).

The stabilizer of the base point $`[e_0]` consists of the unitary matrices whose column $`0` is a
unit quaternion multiple of $`e_0`; these are exactly the block-diagonal matrices
$`\operatorname{diag}(q, B)` with $`q \in \operatorname{Sp}(1)`, the unit quaternions, and
$`B \in \operatorname{Sp}(n)`
({forward}`TauCeti.QuaternionicProjectiveSpace.range_unitaryProdBlockSucc_eq_stabilizer`, through
{name}`Matrix.mem_range_unitaryProdBlockSucc_iff`). As $`\operatorname{Sp}(n + 1)` is compact and
$`\mathrm{HP}^n` is Hausdorff, the orbit map $`A \mapsto [A e_0]` induces a homeomorphism

$`\operatorname{Sp}(n + 1) / (\operatorname{Sp}(1) \times \operatorname{Sp}(n)) \simeq_{t} \mathrm{HP}^n`

({forward}`TauCeti.QuaternionicProjectiveSpace.unitaryQuotientHomeomorph`), equivariant for the left
actions of $`\operatorname{Sp}(n + 1)`.

## Main definitions

* {forward}`TauCeti.QuaternionicProjectiveSpace.instMulActionUnitary`: the action
  $`A \cdot [x] = [A x]`.
* {forward}`TauCeti.QuaternionicProjectiveSpace.basePoint`: the point $`[e_0]`.
* {forward}`TauCeti.QuaternionicProjectiveSpace.unitaryQuotientHomeomorph`: the homeomorphism
  $`\operatorname{Sp}(n + 1) / (\operatorname{Sp}(1) \times \operatorname{Sp}(n)) \simeq_{t} \mathrm{HP}^n`,
  $`[A] \mapsto [A e_0]`.

## Main results

* {forward}`TauCeti.QuaternionicProjectiveSpace.instContinuousSMulUnitary`,
  {forward}`TauCeti.QuaternionicProjectiveSpace.instIsPretransitiveUnitary`: the action is
  continuous and transitive.
* {forward}`TauCeti.QuaternionicProjectiveSpace.mem_stabilizer_basePoint_iff`: a quaternionic
  unitary matrix fixes $`[e_0]` exactly when its column $`0` vanishes below the corner.
* {forward}`TauCeti.QuaternionicProjectiveSpace.range_unitaryProdBlockSucc_eq_stabilizer`: the
  stabilizer of $`[e_0]` is the block-diagonal subgroup
  $`\operatorname{Sp}(1) \times \operatorname{Sp}(n)`.
* {forward}`TauCeti.QuaternionicProjectiveSpace.unitaryQuotientHomeomorph_mk`,
  {forward}`TauCeti.QuaternionicProjectiveSpace.unitaryQuotientHomeomorph_smul`: the homeomorphism
  sends the coset of $`A` to $`A \cdot [e_0]` and is equivariant.

## References

* N. Steenrod, _The Topology of Fibre Bundles_, Princeton University Press, 1951, §7 (coset
  spaces of the classical groups).
* The structure of this file adapts the comparison of complex projective space with
  $`U(n + 1) / (U(1) \times U(n))` of https://github.com/TauCetiProject/TauCeti/pull/33580 to right
  quaternionic scalars.
-/

public section

noncomputable section

open Metric MulOpposite
open scoped Matrix Quaternion RightActions

namespace TauCeti

namespace QuaternionicProjectiveSpace

variable {n : ℕ}

/-- A quaternionic unitary matrix acts on $`\mathrm{HP}^n` by $`A \cdot [x] = [A x]`. -/
instance instSMulUnitary :
    SMul (unitary (Matrix (Fin (n + 1)) (Fin (n + 1)) ℍ)) (QuaternionicProjectiveSpace n) where
  smul A := QuaternionicProjectiveSpace.lift n (fun x ↦ mk n (A • x)) fun q x ↦ by
    rw [smul_comm, mk_op_smul]

/-- A quaternionic unitary matrix acts on $`\mathrm{HP}^n` by acting on representatives in the unit
sphere. -/
@[simp]
theorem smul_mk (A : unitary (Matrix (Fin (n + 1)) (Fin (n + 1)) ℍ))
    (x : sphere (0 : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ) 1) :
    A • mk n x = mk n (A • x) :=
  QuaternionicProjectiveSpace.lift_mk n _ _ x

/-- *The compact symplectic group $`\operatorname{Sp}(n + 1)` acts on $`\mathrm{HP}^n`* by
$`A \cdot [x] = [A x]`. -/
instance instMulActionUnitary :
    MulAction (unitary (Matrix (Fin (n + 1)) (Fin (n + 1)) ℍ)) (QuaternionicProjectiveSpace n) where
  one_smul p := by
    induction p using QuaternionicProjectiveSpace.inductionOn with
    | h x => rw [smul_mk, one_smul]
  mul_smul A B p := by
    induction p using QuaternionicProjectiveSpace.inductionOn with
    | h x => rw [smul_mk, smul_mk, smul_mk, mul_smul]

/-- The action of $`\operatorname{Sp}(n + 1)` on $`\mathrm{HP}^n` is continuous. -/
instance instContinuousSMulUnitary :
    ContinuousSMul (unitary (Matrix (Fin (n + 1)) (Fin (n + 1)) ℍ))
      (QuaternionicProjectiveSpace n) where
  continuous_smul := by
    -- `id × mk` is a quotient map, through which the action is the projection of the action on
    -- the unit sphere.
    have hq := ((IsOpenQuotientMap.id
      (X := unitary (Matrix (Fin (n + 1)) (Fin (n + 1)) ℍ))).prodMap
        (isOpenQuotientMap_mk n)).isQuotientMap
    rw [hq.continuous_iff]
    exact ((continuous_mk n).comp continuous_smul).congr fun p ↦ (smul_mk p.1 p.2).symm

variable (n) in
/-- The *base point* $`[e_0]` of $`\mathrm{HP}^n`, the quaternionic line spanned by the first
standard basis vector. -/
def basePoint : QuaternionicProjectiveSpace n :=
  mk n ⟨WithLp.toLp 2 (Pi.single 0 1), by simp⟩

variable (n) in
/-- The base point of $`\mathrm{HP}^n` is the class of the first standard basis vector $`e_0`. -/
theorem basePoint_def : basePoint n = mk n ⟨WithLp.toLp 2 (Pi.single 0 1), by simp⟩ :=
  (rfl)

/-- *The compact symplectic group acts transitively on $`\mathrm{HP}^n`*: every point is $`[A e_0]`
for some quaternionic unitary matrix $`A`. -/
instance instIsPretransitiveUnitary :
    MulAction.IsPretransitive (unitary (Matrix (Fin (n + 1)) (Fin (n + 1)) ℍ))
      (QuaternionicProjectiveSpace n) := by
  refine .of_orbit (x₀ := basePoint n) fun p ↦ ?_
  induction p using QuaternionicProjectiveSpace.inductionOn with
  | h x =>
    obtain ⟨A, hA⟩ := MulAction.exists_smul_eq
      (unitary (Matrix (Fin (n + 1)) (Fin (n + 1)) ℍ))
      ⟨WithLp.toLp 2 (Pi.single 0 1), by simp⟩ x
    exact ⟨A, by rw [basePoint_def, smul_mk, hA]⟩

/-- *The stabilizer of $`[e_0]`*: a quaternionic unitary matrix fixes the base point of
$`\mathrm{HP}^n` exactly when its column $`0` vanishes below the corner, that is, when it maps
$`e_0` to a quaternionic multiple of $`e_0`. -/
theorem mem_stabilizer_basePoint_iff {A : unitary (Matrix (Fin (n + 1)) (Fin (n + 1)) ℍ)} :
    A ∈ MulAction.stabilizer (unitary (Matrix (Fin (n + 1)) (Fin (n + 1)) ℍ)) (basePoint n) ↔
      ∀ i : Fin n, A.val i.succ 0 = 0 := by
  rw [MulAction.mem_stabilizer_iff, basePoint_def, smul_mk, mk_eq_mk_iff]
  constructor
  · rintro ⟨q, hq⟩ i
    have h := congrArg (fun v : sphere (0 : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ) 1 ↦
      WithLp.ofLp (v : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ) i.succ) hq
    simp only [Sphere.coe_op_sphere_smul, coe_quaternionUnitary_smul_sphere,
      quaternionUnitaryIsometry_apply, WithLp.ofLp_smul, WithLp.ofLp_toLp,
      Matrix.mulVec_single_one] at h
    simpa [Fin.succ_ne_zero] using h.symm
  · intro hA
    -- The image of `e₀` is its column `0`, the multiple `e₀ A₀₀`, and `A₀₀` is a unit quaternion.
    obtain ⟨⟨q, B⟩, hqB⟩ := Matrix.mem_range_unitaryProdBlockSucc_iff.2 hA
    refine ⟨⟨q, by simp [CStarRing.norm_of_mem_unitary q.property]⟩, Subtype.ext ?_⟩
    refine PiLp.ext fun i ↦ ?_
    simp only [Sphere.coe_op_sphere_smul, coe_quaternionUnitary_smul_sphere,
      quaternionUnitaryIsometry_apply, WithLp.ofLp_smul, WithLp.ofLp_toLp,
      Matrix.mulVec_single_one, unop_op]
    refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp [← hqB, Fin.succ_ne_zero]

/-- *The stabilizer of $`[e_0]` is $`\operatorname{Sp}(1) \times \operatorname{Sp}(n)`*: it is the
image of the block-diagonal embedding $`(q, B) \mapsto \operatorname{diag}(q, B)` of
$`\operatorname{Sp}(1) \times \operatorname{Sp}(n)` in $`\operatorname{Sp}(n + 1)`. -/
theorem range_unitaryProdBlockSucc_eq_stabilizer :
    (Matrix.unitaryProdBlockSucc ℍ n).range =
      MulAction.stabilizer (unitary (Matrix (Fin (n + 1)) (Fin (n + 1)) ℍ)) (basePoint n) := by
  ext A
  rw [Matrix.mem_range_unitaryProdBlockSucc_iff, mem_stabilizer_basePoint_iff]

/-- The orbit map $`A \mapsto A \cdot [e_0]` of $`\operatorname{Sp}(n + 1)` on $`\mathrm{HP}^n` is
continuous. -/
private theorem continuous_smul_basePoint :
    Continuous fun A : unitary (Matrix (Fin (n + 1)) (Fin (n + 1)) ℍ) ↦ A • basePoint n :=
  continuous_id.smul continuous_const

variable (n) in
/-- *Quaternionic projective space is the homogeneous space
$`\operatorname{Sp}(n + 1) / (\operatorname{Sp}(1) \times \operatorname{Sp}(n))`*: the orbit map
$`A \mapsto [A e_0]` induces a homeomorphism from the quotient of the compact symplectic group
$`\operatorname{Sp}(n + 1)` by the block-diagonal subgroup
$`\operatorname{Sp}(1) \times \operatorname{Sp}(n)` onto $`\mathrm{HP}^n`. -/
def unitaryQuotientHomeomorph :
    unitary (Matrix (Fin (n + 1)) (Fin (n + 1)) ℍ) ⧸ (Matrix.unitaryProdBlockSucc ℍ n).range ≃ₜ
      QuaternionicProjectiveSpace n :=
  (Homeomorph.Quotient.congrRight fun _ _ ↦ by
      rw [range_unitaryProdBlockSucc_eq_stabilizer]).trans
    (quotientStabilizerHomeomorph _ (basePoint n) continuous_smul_basePoint)

/-- The homeomorphism
$`\operatorname{Sp}(n + 1) / (\operatorname{Sp}(1) \times \operatorname{Sp}(n)) \simeq_{t} \mathrm{HP}^n`
sends the coset of {lean}`A` to $`A \cdot [e_0]`. -/
@[simp]
theorem unitaryQuotientHomeomorph_mk (A : unitary (Matrix (Fin (n + 1)) (Fin (n + 1)) ℍ)) :
    unitaryQuotientHomeomorph n (QuotientGroup.mk A) = A • basePoint n :=
  quotientStabilizerHomeomorph_mk _ (basePoint n) continuous_smul_basePoint A

/-- The homeomorphism
$`\operatorname{Sp}(n + 1) / (\operatorname{Sp}(1) \times \operatorname{Sp}(n)) \simeq_{t} \mathrm{HP}^n`
is equivariant for the left actions of $`\operatorname{Sp}(n + 1)`. -/
theorem unitaryQuotientHomeomorph_smul (A : unitary (Matrix (Fin (n + 1)) (Fin (n + 1)) ℍ))
    (q : unitary (Matrix (Fin (n + 1)) (Fin (n + 1)) ℍ) ⧸ (Matrix.unitaryProdBlockSucc ℍ n).range) :
    unitaryQuotientHomeomorph n (A • q) = A • unitaryQuotientHomeomorph n q := by
  induction q using QuotientGroup.induction_on with
  | H B => rw [MulAction.Quotient.smul_mk, unitaryQuotientHomeomorph_mk,
      unitaryQuotientHomeomorph_mk, smul_eq_mul, mul_smul]

end QuaternionicProjectiveSpace

end TauCeti
