/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Spin.Polarization.Map
public import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
import TauCeti.LinearAlgebra.CliffordAlgebra.Contraction
import TauCeti.LinearAlgebra.CliffordAlgebra.Functoriality
import TauCeti.LinearAlgebra.ExteriorAlgebra.Contraction
import TauCeti.LinearAlgebra.QuadraticForm.Isometry
import scripts.DocRoles

set_option doc.verso true

/-!
# The spinor module of a polarized quadratic space

A polarization of a quadratic space $`(V, Q)` splits it as $`W \oplus W' \oplus L`, with $`W` and
$`W'` isotropic and in perfect {name}`QuadraticMap.polar`-pairing and $`L` an orthogonal remainder
carried by a scalar coordinate. This file turns the exterior algebra $`\bigwedge^\bullet W` into a
module over the Clifford algebra of $`Q` — the Fock model of the spinor representation. Classically,
over $`\mathbb{C}`, it is the carrier of the spin and half-spin representations, which no tensor
power of $`V` contains; that statement belongs to the complex theory and is not proved here.

The three summands act by three visibly different operators on $`S = \bigwedge^\bullet W`:

* a vector of $`W` acts by exterior multiplication ({forward}`TauCeti.SpinPolarizationData.wedge`),
  a _creation_ operator;
* a vector of $`W'` acts by contraction against the functional {name}`QuadraticMap.polar`
  $`(Q, \cdot, y)` that the polarization pairing attaches to it
  ({forward}`TauCeti.SpinPolarizationData.contract`), an _annihilation_ operator;
* a vector of the remainder acts by its scalar coordinate times the grade involution, or _parity_
  operator, of $`\bigwedge^\bullet W` ({forward}`TauCeti.SpinPolarizationData.lineOperator`), which
  supplies the extra generator in odd dimension.

Assembled into one linear map {forward}`TauCeti.SpinPolarizationData.cliffordOperator`, these
satisfy the Clifford relation, and the universal property then produces the algebra homomorphism
{forward}`TauCeti.spinAction`. The coefficient in the relation is not a prose "twice": the
computation of {forward}`TauCeti.SpinPolarizationData.cliffordOperator_sq` runs through
{name}`QuadraticMap.polar`, which enters through the creation–annihilation anticommutator
{forward}`TauCeti.SpinPolarizationData.contract_wedge` and through nothing else.

The exterior algebra is Mathlib's {name}`ExteriorAlgebra` over $`K` of $`W`, which _is_ the
{name}`CliffordAlgebra` of the zero {name}`QuadraticForm` over $`K` on $`W`, so the interior product
is the zero-form specialization of {name}`CliffordAlgebra.contractLeft` and the parity operator is
the zero-form specialization of {name}`CliffordAlgebra.involute`; there is no bespoke
exterior-algebra vocabulary here. Everything holds over an arbitrary commutative ring, since
{name}`TauCeti.SpinPolarizationData` already carries the isotropy and pairing that the relation
needs; no invertibility of $`2` is used.

Surjectivity of {forward}`TauCeti.spinAction` onto {name}`Module.End`, the $`K`-linear endomorphisms
of $`S`, when the summand {name}`TauCeti.SpinPolarizationData.W` of $`P` is finite free, and its
restriction to $`\operatorname{pinGroup}(Q)` and $`\operatorname{spinGroup}(Q)`, are in
{module -checked}`TauCeti.RepresentationTheory.Spin.Representation`; the half-spin summands are in
{module -checked}`TauCeti.RepresentationTheory.Spin.HalfSpin.Basic`.

## Main definitions

* {forward}`TauCeti.SpinPolarizationData.wedge`, {forward}`TauCeti.SpinPolarizationData.contract`,
  {forward}`TauCeti.SpinPolarizationData.lineOperator`: the three component operators on
  $`\bigwedge^\bullet W`.
* {forward}`TauCeti.SpinPolarizationData.cliffordOperator`: the operator $`c(v)` on
  $`\bigwedge^\bullet W` attached to a vector $`v` of $`V`, assembled from them.
* {forward}`TauCeti.spinAction`: the resulting {name}`CliffordAlgebra` $`Q`-module structure on
  $`\bigwedge^\bullet W`.

## Main results

* {forward}`TauCeti.SpinPolarizationData.cliffordOperator_coe_W`,
  {forward}`TauCeti.SpinPolarizationData.cliffordOperator_coe_W'` and
  {forward}`TauCeti.SpinPolarizationData.cliffordOperator_coe_line`: the operator of a vector of a
  single summand, in terms of the component operator of that summand.
* {forward}`TauCeti.SpinPolarizationData.cliffordOperator_coe_W_mem_evenOdd`,
  {forward}`TauCeti.SpinPolarizationData.cliffordOperator_coe_W'_mem_evenOdd` and
  {forward}`TauCeti.SpinPolarizationData.spinAction_ι_mul_ι_mem_evenOdd`: a vector of $`W` or $`W'`
  shifts the exterior parity by one, so a product of two such vectors preserves it.
* {forward}`TauCeti.SpinPolarizationData.contract_wedge`: the only anticommutation relation between
  the component operators that is not zero, and the one carrying the polarization pairing.
* {forward}`TauCeti.SpinPolarizationData.cliffordOperator_sq`: the Clifford relation
  $`c v \circ c v = Q v \cdot 1`.
* {forward}`TauCeti.spinAction_ι_wedge`, {forward}`TauCeti.spinAction_ι_contract` and
  {forward}`TauCeti.spinAction_ι_lineOperator`: the three summands act by exterior multiplication,
  contraction, and the parity operator.
* {forward}`TauCeti.exists_spinAction_eq_mul`: left multiplication by any element of
  $`\bigwedge^\bullet W` is the action of some Clifford element.
* {forward}`TauCeti.SpinPolarizationData.spinAction_map_comp_exteriorAlgebraMap`: naturality of the
  Fock action along an isometric embedding of one polarization into another.
* {forward}`TauCeti.SpinPolarizationData.spinAction_equivOfIsometry_comp_exteriorAlgebraMap`:
  naturality of the Fock action along transport of a polarization by an isometric equivalence.

## References

* H. B. Lawson and M.-L. Michelsohn, _Spin Geometry_ (1989), Chapter I §5.
-/

public section

open CliffordAlgebra QuadraticMap

namespace TauCeti

universe u v v₁ v₂

namespace SpinPolarizationData

variable {K : Type u} [CommRing K] {V : Type v} [AddCommGroup V] [Module K V]
  {Q : QuadraticForm K V} (P : SpinPolarizationData Q)

/-- *The creation operator*: a vector of the isotropic summand {name}`W` acts on
$`\bigwedge^\bullet W` by exterior multiplication. -/
noncomputable def wedge : P.W →ₗ[K] Module.End K (ExteriorAlgebra K P.W) :=
  (LinearMap.mul K (ExteriorAlgebra K P.W)).comp (ExteriorAlgebra.ι K)

@[simp, grind =]
theorem wedge_apply (x : P.W) (s : ExteriorAlgebra K P.W) :
    P.wedge x s = ExteriorAlgebra.ι K x * s :=
  -- `(rfl)`, not `rfl`: the body of `wedge` is not `@[expose]`d.
  (rfl)

/-- *The annihilation operator*: a vector $`y` of the second isotropic summand {name}`W'` acts on
$`\bigwedge^\bullet W` by contraction against the functional
$`x \mapsto \operatorname{polar}(Q, x, y)` that the polarization pairing attaches to it. -/
noncomputable def contract : P.W' →ₗ[K] Module.End K (ExteriorAlgebra K P.W) :=
  (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm K P.W))).comp
    P.pairingEquiv.toLinearMap

@[simp, grind =]
theorem contract_apply (y : P.W') (s : ExteriorAlgebra K P.W) :
    P.contract y s = CliffordAlgebra.contractLeft (P.pairingEquiv y) s :=
  -- `(rfl)`, not `rfl`: the body of `contract` is not `@[expose]`d.
  (rfl)

/-- *The parity operator*: a vector of the orthogonal remainder acts on $`\bigwedge^\bullet W` by
its scalar coordinate times the grade involution {name}`CliffordAlgebra.involute` of the exterior
algebra. The involution anticommutes with both the creation and the annihilation operators, and the
scalar coordinate is the normalization that makes the square of this operator $`Q(z)`. -/
noncomputable def lineOperator : P.line →ₗ[K] Module.End K (ExteriorAlgebra K P.W) :=
  (LinearMap.toSpanSingleton K (Module.End K (ExteriorAlgebra K P.W))
    (CliffordAlgebra.involute (Q := (0 : QuadraticForm K P.W))).toLinearMap).comp
    P.lineCoordinate

@[simp, grind =]
theorem lineOperator_apply (z : P.line) (s : ExteriorAlgebra K P.W) :
    P.lineOperator z s = P.lineCoordinate z • CliffordAlgebra.involute s :=
  -- `(rfl)`, not `rfl`: the body of `lineOperator` is not `@[expose]`d.
  (rfl)

/-- *The Clifford operator* of a vector: the assembly of the creation, annihilation and parity
operators along the polarization coordinates. -/
noncomputable def cliffordOperator : V →ₗ[K] Module.End K (ExteriorAlgebra K P.W) :=
  ((P.wedge.coprod P.contract).coprod P.lineOperator).comp
    P.decompositionEquiv.symm.toLinearMap

/-- On the isotropic summand {name}`W` the Clifford operator is the creation operator. -/
@[simp, grind =]
theorem cliffordOperator_coe_W (x : P.W) : P.cliffordOperator (x : V) = P.wedge x := by
  simp [cliffordOperator]

/-- On the second isotropic summand {name}`W'` the Clifford operator is the annihilation operator.
-/
@[simp, grind =]
theorem cliffordOperator_coe_W' (y : P.W') : P.cliffordOperator (y : V) = P.contract y := by
  simp [cliffordOperator]

/-- Every vector of {name}`W` shifts the exterior parity by one. -/
theorem cliffordOperator_coe_W_mem_evenOdd (x : P.W) {j : ZMod 2}
    {s : ExteriorAlgebra K P.W} (hs : s ∈ evenOdd (0 : QuadraticForm K P.W) j) :
    P.cliffordOperator (x : V) s ∈ evenOdd (0 : QuadraticForm K P.W) (j + 1) := by
  rw [P.cliffordOperator_coe_W, P.wedge_apply, ← add_comm (1 : ZMod 2) j]
  exact SetLike.mul_mem_graded (ι_mem_evenOdd_one (0 : QuadraticForm K P.W) x) hs

/-- Every vector of {name}`W'` shifts the exterior parity by one. -/
theorem cliffordOperator_coe_W'_mem_evenOdd (y : P.W') {j : ZMod 2}
    {s : ExteriorAlgebra K P.W} (hs : s ∈ evenOdd (0 : QuadraticForm K P.W) j) :
    P.cliffordOperator (y : V) s ∈ evenOdd (0 : QuadraticForm K P.W) (j + 1) := by
  rw [P.cliffordOperator_coe_W', P.contract_apply]
  exact CliffordAlgebra.contractLeft_mem_evenOdd _ hs

/-- On the orthogonal remainder the Clifford operator is the scaled parity operator. -/
@[simp, grind =]
theorem cliffordOperator_coe_line (z : P.line) : P.cliffordOperator (z : V) = P.lineOperator z := by
  simp [cliffordOperator]

/-! ### The squares and the anticommutators of the component operators

Expanding the Clifford relation in polarization coordinates produces six terms: the squares of the
three component operators, and the three anticommutators between distinct ones. Five are statements
about a single Clifford algebra and come from elsewhere. The two isotropic squares vanish —
{name}`ExteriorAlgebra.ι_sq_zero` for creation and {name}`CliffordAlgebra.contractLeft_contractLeft`
for annihilation — whereas the parity square does not: it is the identity, by
{name}`CliffordAlgebra.involute_involute`, which is what makes the remainder coordinate contribute
$`Q(z)` rather than $`0`. Parity anticommutes with each of the other two, by
{name}`CliffordAlgebra.involute_ι` through {name}`map_mul` and by
{name}`CliffordAlgebra.involute_contractLeft`. The sixth term, the creation–annihilation
anticommutator, is the only one that sees the polarization and the only nonzero one among the three;
it is recorded here. -/

/-- *Creation and annihilation anticommute up to the pairing*: this is the one anticommutator
that is not zero, and the scalar it produces is the polar form of the two vectors. It is what pins
the coefficient of the Clifford relation to {name}`QuadraticMap.polar`. -/
@[grind =]
theorem contract_wedge (x : P.W) (y : P.W') (s : ExteriorAlgebra K P.W) :
    P.contract y (P.wedge x s) =
      polar Q (x : V) (y : V) • s - P.wedge x (P.contract y s) := by
  rw [contract_apply, wedge_apply, CliffordAlgebra.contractLeft_ι_mul, P.pairingEquiv_apply,
    wedge_apply, contract_apply]

/-- The quadratic form of a vector in polarization coordinates: both isotropic summands drop out
and the remainder is orthogonal to them, so only the pairing term and the remainder survive. -/
@[simp, grind =]
theorem quadraticForm_coe_add_coe_add_coe (x : P.W) (y : P.W') (z : P.line) :
    Q ((x : V) + (y : V) + (z : V)) = polar Q (x : V) (y : V) + Q (z : V) := by
  have hxz : polar Q (x : V) (z : V) = 0 := by
    rw [polar_comm]
    exact P.line_orthogonal_W z x
  have hyz : polar Q (y : V) (z : V) = 0 := by
    rw [polar_comm]
    exact P.line_orthogonal_W' z y
  rw [QuadraticMap.map_add Q, QuadraticMap.map_add Q, P.isotropic_W, P.isotropic_W',
    polar_add_left, hxz, hyz]
  ring

/-- *The Clifford relation for the spinor operators*: squaring the operator of a vector {lean}`v`
returns the scalar {lean}`Q v`. The three cross terms are exactly the three anticommutators —
creation against annihilation contributes the pairing, and parity against each of the other two
cancels — so the coefficient is read off {name}`QuadraticMap.polar`, not assumed. -/
theorem cliffordOperator_sq (v : V) :
    P.cliffordOperator v * P.cliffordOperator v
      = algebraMap K (Module.End K (ExteriorAlgebra K P.W)) (Q v) := by
  obtain ⟨c, rfl⟩ := P.decompositionEquiv.surjective v
  obtain ⟨⟨x, y⟩, z⟩ := c
  rw [P.decompositionEquiv_apply]
  have hc : P.cliffordOperator ((x : V) + (y : V) + (z : V))
      = P.wedge x + P.contract y + P.lineOperator z := by
    simp only [map_add, P.cliffordOperator_coe_W, P.cliffordOperator_coe_W',
      P.cliffordOperator_coe_line]
  rw [hc, P.quadraticForm_coe_add_coe_add_coe, ← P.lineCoordinate_sq z]
  apply LinearMap.ext
  intro s
  simp only [mul_apply_eq_comp, LinearMap.add_apply, Module.algebraMap_end_apply,
    wedge_apply, contract_apply, lineOperator_apply, map_add, map_smul, mul_add,
    ← mul_assoc, ExteriorAlgebra.ι_sq_zero, zero_mul,
    CliffordAlgebra.contractLeft_ι_mul, CliffordAlgebra.contractLeft_contractLeft,
    map_mul, CliffordAlgebra.involute_ι, neg_mul,
    CliffordAlgebra.involute_contractLeft,
    CliffordAlgebra.involute_involute, P.pairingEquiv_apply]
  module

end SpinPolarizationData

/-- *The spinor representation of the Clifford algebra*: {lean}`CliffordAlgebra Q` acts on the
exterior algebra $`S = \bigwedge^\bullet W` of the isotropic summand of a polarization, by exterior
multiplication for $`W`, by contraction against the polar pairing for $`W'`, and by a multiple of
the parity operator for the orthogonal remainder.

This is the Fock model of the spin module. Classically — over an algebraically closed field of
characteristic different from $`2`, with {lean}`Q` nondegenerate and finite-dimensional — it is an
isomorphism onto {name}`Module.End`, the $`K`-linear endomorphisms of $`S`, in even dimension, and
in odd dimension it factors through one of the two central-idempotent summands of the Clifford
algebra; neither statement is proved here, and neither is claimed at the generality of this
definition. -/
noncomputable def spinAction {K : Type u} [CommRing K] {V : Type v} [AddCommGroup V] [Module K V]
    (Q : QuadraticForm K V) (P : SpinPolarizationData Q) :
    CliffordAlgebra Q →ₐ[K] Module.End K (ExteriorAlgebra K P.W) :=
  CliffordAlgebra.lift Q ⟨P.cliffordOperator, P.cliffordOperator_sq⟩

variable {K : Type u} [CommRing K] {V : Type v} [AddCommGroup V] [Module K V]
  {Q : QuadraticForm K V} (P : SpinPolarizationData Q)

@[simp, grind =]
theorem spinAction_ι (v : V) :
    spinAction Q P (CliffordAlgebra.ι Q v) = P.cliffordOperator v :=
  CliffordAlgebra.lift_ι_apply _ _ v

/-- A vector of the isotropic summand $`W` acts on the spin module by exterior multiplication. -/
theorem spinAction_ι_wedge (x : P.W) (s : ExteriorAlgebra K P.W) :
    spinAction Q P (CliffordAlgebra.ι Q x) s = ExteriorAlgebra.ι K x * s := by
  rw [spinAction_ι, P.cliffordOperator_coe_W, P.wedge_apply]

/-- A vector of the second isotropic summand $`W'` acts on the spin module by contraction against
the functional the polarization pairing attaches to it. -/
theorem spinAction_ι_contract (y : P.W') (s : ExteriorAlgebra K P.W) :
    spinAction Q P (CliffordAlgebra.ι Q y) s =
      CliffordAlgebra.contractLeft (P.pairingEquiv y) s := by
  rw [spinAction_ι, P.cliffordOperator_coe_W', P.contract_apply]

/-- A vector of the orthogonal remainder acts on the spin module by its scalar coordinate times
the parity operator. -/
theorem spinAction_ι_lineOperator (z : P.line) (s : ExteriorAlgebra K P.W) :
    spinAction Q P (CliffordAlgebra.ι Q z) s =
      P.lineCoordinate z • CliffordAlgebra.involute s := by
  rw [spinAction_ι, P.cliffordOperator_coe_line, P.lineOperator_apply]

/-- *Left multiplication by a multivector is a Fock operator*: for every
$`a \in \bigwedge^\bullet W` some Clifford element acts on the spin module as left multiplication by
{lean}`a`. The exterior algebra is generated by $`W`, whose vectors act by exterior multiplication
({name}`TauCeti.spinAction_ι_wedge`). -/
theorem exists_spinAction_eq_mul (a : ExteriorAlgebra K P.W) :
    ∃ y : CliffordAlgebra Q, ∀ b, spinAction Q P y b = a * b := by
  induction a using ExteriorAlgebra.induction with
  | algebraMap r => exact ⟨algebraMap K _ r, fun b => by simp [Algebra.smul_def]⟩
  | ι m => exact ⟨CliffordAlgebra.ι Q (m : V), fun b => spinAction_ι_wedge P m b⟩
  | mul a b ha hb =>
    obtain ⟨x, hx⟩ := ha
    obtain ⟨y, hy⟩ := hb
    exact ⟨x * y, fun c => by simp [hx, hy, mul_assoc]⟩
  | add a b ha hb =>
    obtain ⟨x, hx⟩ := ha
    obtain ⟨y, hy⟩ := hb
    exact ⟨x + y, fun c => by simp [hx, hy, add_mul]⟩

namespace SpinPolarizationData

/-- A product of two vectors that each shift the exterior parity by one preserves it. -/
theorem spinAction_ι_mul_ι_mem_evenOdd {u v : V}
    (hu : ∀ {j : ZMod 2} {s : ExteriorAlgebra K P.W},
      s ∈ evenOdd (0 : QuadraticForm K P.W) j →
        P.cliffordOperator u s ∈ evenOdd (0 : QuadraticForm K P.W) (j + 1))
    (hv : ∀ {j : ZMod 2} {s : ExteriorAlgebra K P.W},
      s ∈ evenOdd (0 : QuadraticForm K P.W) j →
        P.cliffordOperator v s ∈ evenOdd (0 : QuadraticForm K P.W) (j + 1))
    {j : ZMod 2} {s : ExteriorAlgebra K P.W} (hs : s ∈ evenOdd (0 : QuadraticForm K P.W) j) :
    spinAction Q P (ι Q u * ι Q v) s ∈ evenOdd (0 : QuadraticForm K P.W) j := by
  have htwice : ∀ c : ZMod 2, c + 1 + 1 = c := by decide
  rw [map_mul, mul_apply_eq_comp, spinAction_ι, spinAction_ι, ← htwice j]
  exact hu (hv hs)

/-! ### Naturality of the Fock action -/

section Fock

variable {K : Type u} [CommRing K] {V₁ : Type v₁} [AddCommGroup V₁] [Module K V₁]
  {V₂ : Type v₂} [AddCommGroup V₂] [Module K V₂]
  {Q₁ : QuadraticForm K V₁} {Q₂ : QuadraticForm K V₂}
  (P₁ : SpinPolarizationData Q₁) (P₂ : SpinPolarizationData Q₂)
  {f : Q₁ →qᵢ Q₂} {g : P₁.W →ₗ[K] P₂.W}

/-- *The Fock action is natural along an isometric embedding of polarizations.* Let {lean}`f` be an
isometry from the space of a polarization {lean}`P₁` to the space of a polarization {lean}`P₂`,
acting on {lean}`P₁.W` through a linear map {lean}`g` into {lean}`P₂.W`, carrying {lean}`P₁.W'` into
{lean}`P₂.W'`, and carrying each vector of the remainder of {lean}`P₁` to a vector of the remainder
of {lean}`P₂` with the same coordinate. Then the exterior-algebra map induced by {lean}`g`
intertwines the Fock action of every Clifford element {lean}`x` with the Fock action of its image
under the Clifford algebra map induced by {lean}`f`. -/
theorem spinAction_map_comp_exteriorAlgebraMap
    (hline : ∀ z : P₁.line, ∃ z' : P₂.line,
      f z = z' ∧ P₂.lineCoordinate z' = P₁.lineCoordinate z)
    (hW : ∀ w : P₁.W, f w = g w) (hW' : ∀ y : P₁.W', f y ∈ P₂.W') (x : CliffordAlgebra Q₁) :
    spinAction Q₂ P₂ (CliffordAlgebra.map f x) ∘ₗ (ExteriorAlgebra.map g).toLinearMap =
      (ExteriorAlgebra.map g).toLinearMap ∘ₗ spinAction Q₁ P₁ x := by
  symm
  refine CliffordAlgebra.comp_eq_map_comp_of_forall_ι (S := K)
    (ρ₁ := spinAction Q₁ P₁) (ρ₂ := spinAction Q₂ P₂)
    (U := (ExteriorAlgebra.map g).toLinearMap) (fun v => ?_) x
  symm
  obtain ⟨⟨⟨w, y⟩, l⟩, rfl⟩ := P₁.decompositionEquiv.surjective v
  obtain ⟨l', hl', hcoord⟩ := hline l
  -- The isometry `f` transports the polar pairing of `P₁` to that of `P₂`.
  have hpair : P₂.pairingEquiv ⟨f y, hW' y⟩ ∘ₗ g = P₁.pairingEquiv y :=
    LinearMap.ext fun x => by
      rw [LinearMap.comp_apply, P₂.pairingEquiv_apply, P₁.pairingEquiv_apply, ← hW,
        QuadraticMap.Isometry.polar_apply]
  have hy : f y = ((⟨f y, hW' y⟩ : P₂.W') : V₂) := (rfl)
  refine LinearMap.ext fun s => ?_
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    P₁.decompositionEquiv_apply, map_add, LinearMap.add_apply, hW, hl']
  rw [hy, spinAction_ι_wedge, spinAction_ι_contract, spinAction_ι_lineOperator, spinAction_ι_wedge,
    spinAction_ι_contract, spinAction_ι_lineOperator, map_mul, ExteriorAlgebra.map_apply_ι,
    ExteriorAlgebra.contractLeft_map, hpair, map_smul, ExteriorAlgebra.map_involute, hcoord]

/-- *The Fock action is natural along transport of polarizations.* For an isometric equivalence
{lean}`e`, the exterior-algebra map $`\bigwedge^\bullet W \to \bigwedge^\bullet (e(W))` induced by
{lean}`e` intertwines the Fock action of {lean}`P` with the Fock action of the transported data
{lean}`P.map e`, through the Clifford algebra isomorphism {lean}`CliffordAlgebra.equivOfIsometry e`.
-/
theorem spinAction_equivOfIsometry_comp_exteriorAlgebraMap (P : SpinPolarizationData Q₁)
    (e : Q₁.IsometryEquiv Q₂) (x : CliffordAlgebra Q₁) :
    spinAction Q₂ (P.map e) (equivOfIsometry e x) ∘ₗ
        (ExteriorAlgebra.map (P.mapWEquiv e).toLinearMap).toLinearMap =
      (ExteriorAlgebra.map (P.mapWEquiv e).toLinearMap).toLinearMap ∘ₗ spinAction Q₁ P x :=
  spinAction_map_comp_exteriorAlgebraMap P (P.map e)
    (fun z ↦ ⟨⟨e z, P.apply_mem_map_line e z⟩, rfl, P.map_lineCoordinate_apply e z _⟩)
    (fun w ↦ (P.coe_mapWEquiv_apply e w).symm) (P.apply_mem_map_W' e) x

end Fock

end SpinPolarizationData

end TauCeti
