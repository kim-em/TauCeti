/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.ComplexProjectiveSpace.Hopf.Principal
public import TauCeti.Topology.ComplexProjectiveSpace.Hopf.Torus
public import TauCeti.Topology.VectorBundle.Associated.Circle.Character
import scripts.DocRoles

set_option doc.verso true

/-!
# The lines of the characters of a torus on its finite models

Let $`T = (S^1)^{\iota}` be the torus of a finite type $`\iota`, and let
$`ET_n = (S^{2n+1})^{\iota} \to BT_n = (CP^n)^{\iota}` be its $`n`-th finite model
({name}`TauCeti.ComplexProjectiveSpace.torusModelPrincipalBundle`), on which $`T` acts on the right
by $`x \cdot t = t \cdot x`. A continuous character $`\chi : T \to U(1)` gives the complex line
bundle $`ET_n \times_{\chi} \mathbb{C}` over $`(CP^n)^{\iota}`, the Borel construction of the weight
line $`\mathbb{C}_{\chi}` over a point, and with it the class
$`c_1(ET_n \times_{\chi} \mathbb{C}) \in H^2((CP^n)^{\iota}; \mathbb{Z})`
({name}`TauCeti.PrincipalBundle.characterFirstChernClass`). This file computes these classes in
terms of the first Chern class

$`c = c_1(S^{2n+1} \times_{U(1)} \mathbb{C}) \in H^2(CP^n; \mathbb{Z})`

of the line of the Hopf bundle ({forward}`TauCeti.ComplexProjectiveSpace.hopfLineFirstChernClass`),
on which $`U(1)` acts on the right by scalar multiplication, $`v \cdot u = u \cdot v`. This line is
the tautological line $`O(-1)`, by $`[v, w] \mapsto w v`; that identification is made in
{module -checked}`TauCeti.Topology.ComplexProjectiveSpace.Hopf.Tautological`. Write
$`p_i : (CP^n)^{\iota} \to CP^n` for the projections and $`\chi_i(t) = t_i` for the coordinate
characters ({forward}`TauCeti.ComplexProjectiveSpace.torusCoordinate`).

The $`i`-th coordinate of a point of $`ET_n` is a point of the Hopf sphere over the $`i`-th
coordinate of its image, and $`(x \cdot t)_i = t_i \cdot x_i = x_i \cdot \chi_i(t)`. So the
coordinate map identifies $`ET_n \times_{\chi_i} U(1)` with the pullback $`p_i^* S^{2n+1}` of the
Hopf bundle, and

$`c_1(ET_n \times_{\chi_i} \mathbb{C}) = p_i^* c`,
$`c_1(ET_n \times_{\chi_i^{-1}} \mathbb{C}) = -p_i^* c`

({forward}`TauCeti.ComplexProjectiveSpace.characterFirstChernClass_torusModel_torusCoordinate`,
{forward}`TauCeti.ComplexProjectiveSpace.characterFirstChernClass_torusModel_inv_torusCoordinate`).
Since the class of the line of a character is additive in the character, the character
$`t \mapsto \prod_i t_i^{a_i}` of weight $`a \in \mathbb{Z}^{\iota}` has the line of class

$`c_1(ET_n \times_{\prod \chi_i^{a_i}} \mathbb{C}) = \sum_i a_i p_i^* c`

({forward}`TauCeti.ComplexProjectiveSpace.characterFirstChernClass_torusModel_prod_zpow`). The sign
comes from the convention $`x \cdot t = t \cdot x` for the right action of $`T` on $`ET_n` by
scalars, under which the lines $`ET_n \times_{\chi_i} \mathbb{C}` of the coordinate characters are
the pulled back tautological lines $`p_i^* O(-1)`; for the right action
$`x \cdot t = t^{-1} \cdot x` they would be the dual lines $`p_i^* O(1)`. For instance, for the
circle ($`\iota` a point) the line of the character $`z \mapsto z^2` has class $`2c`, and on the
two-torus the character $`(z_1, z_2) \mapsto z_1 z_2` has class $`p_1^* c + p_2^* c`.

The finite models are compatible: the inclusion $`ET_n \to ET_{n+1}` is equivariant over the
coordinatewise inclusion $`(CP^n)^{\iota} \to (CP^{n+1})^{\iota}`, so for every character the class
on the $`n`-th model is the pullback of the class on the next one
({forward}`TauCeti.ComplexProjectiveSpace.characterFirstChernClass_torusModel_eq_map_inclusion`).

## Main definitions

* {forward_lean}`TauCeti.ComplexProjectiveSpace.torusCoordinate i`: the coordinate character
  $`t \mapsto t_i` of the torus $`(S^1)^{\iota}`.
* {forward_lean}`TauCeti.ComplexProjectiveSpace.hopfLineFirstChernClass n`: the first Chern class of
  the line of the Hopf bundle $`S^{2n+1} \to CP^n`.

## Main results

* {forward}`TauCeti.ComplexProjectiveSpace.characterFirstChernClass_torusModel_torusCoordinate`: the
  line of $`\chi_i` on $`ET_n` has class $`p_i^* c`.
* {forward}`TauCeti.ComplexProjectiveSpace.characterFirstChernClass_torusModel_inv_torusCoordinate`:
  the line of $`\chi_i^{-1}` on $`ET_n` has class $`-p_i^* c`.
* {forward}`TauCeti.ComplexProjectiveSpace.characterFirstChernClass_torusModel_prod_zpow`: the line
  of the character of weight $`a` has class $`\sum_i a_i p_i^* c`.
* {forward}`TauCeti.ComplexProjectiveSpace.characterFirstChernClass_torusModel_eq_map_inclusion`:
  the classes are compatible with the inclusions of the finite models.

## References

* M. F. Atiyah and R. Bott, _The moment map and equivariant cohomology_, Topology 23 (1984), 1–28,
  §2 (equivariant Euler classes of weight lines).
* D. Husemoller, _Fibre Bundles_, 3rd ed., Graduate Texts in Mathematics 20, Springer, 1994,
  Chapter 17, §3 (first Chern classes of line bundles).
-/

public section

noncomputable section

open Bundle Metric Module MulOpposite

namespace TauCeti.ComplexProjectiveSpace

variable {ι : Type} {n : ℕ}

/-- The *coordinate character* $`t \mapsto t_i` of the torus $`(S^1)^{\iota}`. -/
def torusCoordinate (i : ι) : (ι → sphere (0 : ℂ) 1) →ₜ* Circle where
  toFun t := t i
  map_one' := rfl
  map_mul' _ _ := rfl
  continuous_toFun := continuous_apply i

@[simp]
theorem torusCoordinate_apply (i : ι) (t : ι → sphere (0 : ℂ) 1) : torusCoordinate i t = t i :=
  (rfl)

variable (n) in
/-- The *first Chern class of the Hopf line*: the class
$`c_1(S^{2n+1} \times_{U(1)} \mathbb{C}) \in H^2(CP^n; \mathbb{Z})` of the line associated with the
Hopf bundle, on which $`U(1)` acts on the right by scalar multiplication. -/
def hopfLineFirstChernClass :
    (TopCat.of (ComplexProjectiveSpace n)).singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
      (ModuleCat.of ℤ (ULift.{0} ℤ)) 2 :=
  lineFirstChernClass ℂ (AssociatedBundle Circle (MapFiber (mk n)) ℂ) (finrank_self ℂ)

variable (n) in
/-- The first Chern class of the Hopf line is that of the line associated with the Hopf bundle. -/
theorem hopfLineFirstChernClass_def :
    hopfLineFirstChernClass n =
      lineFirstChernClass ℂ (AssociatedBundle Circle (MapFiber (mk n)) ℂ) (finrank_self ℂ) :=
  (rfl)

variable (n) in
/-- The first Chern class of the Hopf line is the class of the line of the identity character of
the Hopf bundle. -/
theorem characterFirstChernClass_hopf_id :
    PrincipalBundle.characterFirstChernClass (MapFiber (mk n)) (ContinuousMonoidHom.id Circle) =
      hopfLineFirstChernClass n :=
  PrincipalBundle.characterFirstChernClass_id _

/-- The {lean}`i`-th coordinate of a point of the fibre of the finite torus model over {lean}`b`, a
point of the fibre of the Hopf bundle over {lean}`b i`. -/
def torusModelHopfFiber (i : ι) (b : ι → ComplexProjectiveSpace n)
    (x : MapFiber (torusModelProj ι n) b) : MapFiber (mk n) (b i) :=
  ⟨x.val i, (torusModelProj_apply x.val i).symm.trans
    (congrFun x.property i)⟩

@[simp]
theorem coe_torusModelHopfFiber (i : ι) (b : ι → ComplexProjectiveSpace n)
    (x : MapFiber (torusModelProj ι n) b) :
    (torusModelHopfFiber i b x : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) =
      x.val i :=
  (rfl)

/-- The coordinate map turns the right action of the torus into the right action of $`U(1)` on the
Hopf sphere through the coordinate character:
$`(x \cdot t)_i = t_i \cdot x_i = x_i \cdot \chi_i(t)`. -/
theorem torusModelHopfFiber_op_smul (i : ι) (b : ι → ComplexProjectiveSpace n)
    (x : MapFiber (torusModelProj ι n) b) (t : ι → sphere (0 : ℂ) 1) :
    torusModelHopfFiber i b (op t • x) =
      op (torusCoordinate i t) • torusModelHopfFiber i b x := by
  apply Subtype.ext
  rw [MapFiber.coe_smul, hopfRightAction_op_smul, coe_torusModelHopfFiber,
    coe_torusModelHopfFiber, coe_torusModelFiberAction_smul, torusModelRightAction_op_smul]
  -- Both sides are `t i • xᵢ`: on the left through the action of `sphere (0 : ℂ) 1`, on the
  -- right through the action of `Circle`, which is that action read through the definitional
  -- equality of `Circle` with `sphere (0 : ℂ) 1` (as in `hopfRightAction`).
  rfl

variable [Finite ι]

/-- The coordinate map is continuous on total spaces, as a map to the pullback of the Hopf bundle
along the {lean}`i`-th projection. -/
theorem continuous_torusModelHopfFiber (i : ι) :
    Continuous fun x : TotalSpace (ι → sphere (0 : ℂ) 1) (MapFiber (torusModelProj ι n)) ↦
      TotalSpace.mk' Circle (E := ⇑(ContinuousMap.eval (X := fun _ : ι ↦ ComplexProjectiveSpace n)
        i) *ᵖ (MapFiber (mk n))) x.proj (torusModelHopfFiber i x.proj x.snd) :=
  (inducing_pullbackTotalSpaceEmbedding _ _ _).continuous_iff.2
    (continuous_prodMk.2 ⟨FiberBundle.continuous_proj _ _, continuous_induced_rng.2 <|
      (continuous_apply i).comp (continuous_induced_dom (f := fun x : TotalSpace
        (ι → sphere (0 : ℂ) 1) (MapFiber (torusModelProj ι n)) ↦ x.snd.val))⟩)

/-- *The line of a coordinate character.* On the finite torus model
$`(S^{2n+1})^{\iota} \to (CP^n)^{\iota}`, the line of the coordinate character $`t \mapsto t_i` is
the pullback of the Hopf line along the {lean}`i`-th projection, so its first Chern class is
$`p_i^* c`. -/
@[simp]
theorem characterFirstChernClass_torusModel_torusCoordinate (i : ι) :
    PrincipalBundle.characterFirstChernClass (MapFiber (torusModelProj ι n)) (torusCoordinate i) =
      TopCat.singularCohomologyMap
        (TopCat.ofHom (ContinuousMap.eval (X := fun _ : ι ↦ ComplexProjectiveSpace n) i)) 2
        (hopfLineFirstChernClass n) := by
  have := nonempty_fiber_of_nonempty Circle (MapFiber (mk n))
  rw [PrincipalBundle.characterFirstChernClass_eq_of_equivariant _
      (⇑(ContinuousMap.eval (X := fun _ : ι ↦ ComplexProjectiveSpace n) i) *ᵖ (MapFiber (mk n)))
      (torusCoordinate i) (torusModelHopfFiber i) (torusModelHopfFiber_op_smul i)
      (continuous_torusModelHopfFiber i),
    ← PrincipalBundle.characterFirstChernClass_id,
    PrincipalBundle.characterFirstChernClass_pullback, characterFirstChernClass_hopf_id]

/-- *The line of an inverse coordinate character.* On the finite torus model
$`(S^{2n+1})^{\iota} \to (CP^n)^{\iota}`, the line of the character $`t \mapsto t_i^{-1}` has first
Chern class $`-p_i^* c`, minus the pullback of the first Chern class of the Hopf line along the
{lean}`i`-th projection. -/
theorem characterFirstChernClass_torusModel_inv_torusCoordinate (i : ι) :
    PrincipalBundle.characterFirstChernClass (MapFiber (torusModelProj ι n))
        (torusCoordinate i)⁻¹ =
      -TopCat.singularCohomologyMap
        (TopCat.ofHom (ContinuousMap.eval (X := fun _ : ι ↦ ComplexProjectiveSpace n) i)) 2
        (hopfLineFirstChernClass n) := by
  rw [PrincipalBundle.characterFirstChernClass_inv,
    characterFirstChernClass_torusModel_torusCoordinate]

/-- *The line of a weight.* On the finite torus model $`(S^{2n+1})^{\iota} \to (CP^n)^{\iota}`, the
line of the character $`t \mapsto \prod_i t_i^{a_i}` of weight $`a \in \mathbb{Z}^{\iota}` has first
Chern class $`\sum_i a_i p_i^* c`. -/
theorem characterFirstChernClass_torusModel_prod_zpow [Fintype ι] (a : ι → ℤ) :
    PrincipalBundle.characterFirstChernClass (MapFiber (torusModelProj ι n))
        (∏ i, torusCoordinate i ^ a i) =
      ∑ i, a i • TopCat.singularCohomologyMap
        (TopCat.ofHom (ContinuousMap.eval (X := fun _ : ι ↦ ComplexProjectiveSpace n) i)) 2
        (hopfLineFirstChernClass n) := by
  simp

/-- *The finite models are compatible.* For every character {lean}`χ` of the torus, the class of the
line of {lean}`χ` on the model $`(S^{2n+1})^{\iota} \to (CP^n)^{\iota}` is the pullback, along the
coordinatewise inclusion $`(CP^n)^{\iota} \to (CP^{n+1})^{\iota}`, of the class of the line of
{lean}`χ` on the next model. -/
theorem characterFirstChernClass_torusModel_eq_map_inclusion
    (χ : (ι → sphere (0 : ℂ) 1) →ₜ* Circle) :
    PrincipalBundle.characterFirstChernClass (MapFiber (torusModelProj ι n)) χ =
      TopCat.singularCohomologyMap (TopCat.ofHom (ContinuousMap.piMap fun _ : ι ↦ inclusion n)) 2
        (PrincipalBundle.characterFirstChernClass (MapFiber (torusModelProj ι (n + 1))) χ) := by
  have := nonempty_fiber_of_nonempty (ι → sphere (0 : ℂ) 1) (MapFiber (torusModelProj ι (n + 1)))
  -- Instance search does not find the fibre topologies of this pullback in their `∀ b` form,
  -- although it finds each of them.
  let : ∀ b, TopologicalSpace ((⇑(ContinuousMap.piMap fun _ : ι ↦ inclusion n) *ᵖ
    (MapFiber (torusModelProj ι (n + 1)))) b) := fun _ ↦ inferInstance
  have h := PrincipalBundle.characterFirstChernClass_comp_of_equivariant _
    (⇑(ContinuousMap.piMap fun _ : ι ↦ inclusion n) *ᵖ (MapFiber (torusModelProj ι (n + 1))))
    (ContinuousMonoidHom.id _) χ torusModelInclusionFiber
    (fun b x t ↦ torusModelInclusionFiber_op_smul b x t)
    ((inducing_pullbackTotalSpaceEmbedding _ _ _).continuous_iff.2
      (continuous_prodMk.2 ⟨FiberBundle.continuous_proj _ _, continuous_torusModelInclusionFiber⟩))
  rwa [show χ.comp (ContinuousMonoidHom.id _) = χ from ContinuousMonoidHom.ext fun _ ↦ rfl,
    PrincipalBundle.characterFirstChernClass_pullback] at h

end TauCeti.ComplexProjectiveSpace
