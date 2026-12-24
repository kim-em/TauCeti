/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.GaugeModuli.RelationModel.GenusOne
import TauCeti.GroupTheory.GroupAction.ConjAct
import TauCeti.Topology.Algebra.GroupAction.Quotient
import TauCeti.Topology.Algebra.Matrix.UnitaryGroup.SimplyConnected
import scripts.DocRoles

set_option doc.verso true

/-!
# The one-handle model of the twisted $`\operatorname{SU}(r)` representation model

Attaching a single one-handle to a closed surface of genus $`g` gives an elementary bordism to a
surface of genus $`g + 1`. In a handle normal form the holonomies of a central-curvature connection
on the bordism are those $`(A_1, B_1, \ldots, A_g, B_g)` of the incoming surface together with one
free holonomy $`C \in \operatorname{SU}(r)` around the core of the handle, and the outgoing surface
sees the tuple $`(A_1, B_1, \ldots, A_g, B_g, C, 1)` (Wehrheim–Woodward, _Floer field theory for
coprime rank and degree_, Lemma 3.4.5). Since $`[C, 1] = 1`, the twisted relation is unchanged.

The representation model of the handle is therefore the orbit space
{forward_lean}`TauCeti.GaugeModuli.handleModuli r ζ g` of
$`\operatorname{relationSet}(r, \zeta, g) \times \operatorname{SU}(r)` under simultaneous
conjugation, which maps to {forward_lean (ns := TauCeti.GaugeModuli)}`relationModuli r ζ g` by
forgetting the handle holonomy. It carries the two end maps

* {forward}`TauCeti.GaugeModuli.handleModuliIncoming` :
  {forward_lean (ns := TauCeti.GaugeModuli)}`handleModuli r ζ g → relationModuli r ζ g`,
  $`[x, C] \mapsto [x]`, and
* {forward}`TauCeti.GaugeModuli.handleModuliOutgoing` :
  {forward_lean (ns := TauCeti.GaugeModuli)}`handleModuli r ζ g → relationModuli r ζ (g + 1)`,
  $`[x, C] \mapsto [x, (C, 1)]`.

Both are continuous. The outgoing map is a closed embedding for every $`\zeta`: a conjugation
carrying $`(x, (C, 1))` to $`(x', (C', 1))` carries $`(x, C)` to $`(x', C')`. Hence the pair of end
maps embeds the handle model as a closed subspace of
{forward_lean (ns := TauCeti.GaugeModuli)}`relationModuli r ζ g × relationModuli r ζ (g + 1)`; this
is the topological shape of the elementary Lagrangian correspondence of a one-handle. Its image in
the outgoing moduli consists of the classes having a representative whose last holonomy $`B_{g+1}`
is $`1`.

When $`\zeta` is a primitive $`r`-th root of unity, stabilizers on
{forward_lean (ns := TauCeti.GaugeModuli)}`relationSet r ζ g` are central, so each fibre of the
incoming map is a copy of $`\operatorname{SU}(r)`. At genus one, where
{forward_lean (ns := TauCeti.GaugeModuli)}`relationModuli r ζ 1` is a point, the whole handle model
is homeomorphic to $`\operatorname{SU}(r)`; for $`r = 2` this is $`\operatorname{SU}(2)`, a
three-sphere, embedded by the outgoing map in the genus-two moduli. Since $`\operatorname{SU}(r)` is
simply connected, so is the genus-one handle model.

Over the handle model, the framings of the two ends agree. The pullback along the outgoing end map
of the orbit map
{forward_lean (ns := TauCeti.GaugeModuli)}`relationSet r ζ (g + 1) → relationModuli r ζ (g + 1)` is
homeomorphic to $`\operatorname{relationSet}(r, \zeta, g) \times \operatorname{SU}(r)` for every
$`\zeta`. When $`\zeta` is a primitive $`r`-th root of unity, so is the pullback along the incoming
end map of the orbit map
{forward_lean (ns := TauCeti.GaugeModuli)}`relationSet r ζ g → relationModuli r ζ g`, and the
resulting comparison restricts a framing of the outgoing surface to its first $`g` pairs of
holonomies.

## Main definitions

* {forward}`TauCeti.GaugeModuli.handleModuli`: the orbit space of
  $`\operatorname{relationSet}(r, \zeta, g) \times \operatorname{SU}(r)` under simultaneous
  conjugation, with the quotient topology.
* {forward}`TauCeti.GaugeModuli.handleExtend`: the conjugation-equivariant map
  $`(x, C) \mapsto (x, (C, 1))` from
  $`\operatorname{relationSet}(r, \zeta, g) \times \operatorname{SU}(r)` to
  {forward_lean (ns := TauCeti.GaugeModuli)}`relationSet r ζ (g + 1)`.
* {forward}`TauCeti.GaugeModuli.handleModuliIncoming`,
  {forward}`TauCeti.GaugeModuli.handleModuliOutgoing`: the two end maps.
* {forward}`TauCeti.GaugeModuli.handleModuliFiberHomeomorph`: for primitive $`\zeta`, the
  homeomorphism of $`\operatorname{SU}(r)` onto the fibre of the incoming map over the class of
  $`x`.
* {forward}`TauCeti.GaugeModuli.handleModuliGenusOneHomeomorph`: for primitive $`\zeta`, the
  homeomorphism from $`\operatorname{SU}(r)` onto
  {forward_lean (ns := TauCeti.GaugeModuli)}`handleModuli r ζ 1`.
* {forward}`TauCeti.GaugeModuli.handleOutgoingFramingHomeomorph`,
  {forward}`TauCeti.GaugeModuli.handleIncomingFramingHomeomorph`: the pullbacks of the orbit maps of
  the outgoing and incoming surfaces along the end maps, each identified with
  $`\operatorname{relationSet}(r, \zeta, g) \times \operatorname{SU}(r)` (the incoming one for
  primitive $`\zeta`).
* {forward}`TauCeti.GaugeModuli.handleFramingHomeomorph`: for primitive $`\zeta`, the resulting
  comparison of the two pullbacks over
  {forward_lean (ns := TauCeti.GaugeModuli)}`handleModuli r ζ g`.

## Main results

* {forward}`TauCeti.GaugeModuli.isClosedEmbedding_handleModuliOutgoing`: the outgoing map is a
  closed embedding.
* {forward}`TauCeti.GaugeModuli.isClosedEmbedding_handleModuliIncoming_prodMk_outgoing`: the pair of
  end maps is a closed embedding into the product of the end moduli.
* {forward}`TauCeti.GaugeModuli.range_handleModuliOutgoing`: the image of the outgoing map.
* {forward}`TauCeti.GaugeModuli.handleModuliIncoming_surjective`: the incoming map is surjective.
* {forward}`TauCeti.GaugeModuli.quotient_mk_handleModuli_eq_iff_of_isPrimitiveRoot`: for primitive
  $`\zeta`, two points over the same tuple are identified exactly when their handle holonomies
  agree.
* {forward}`TauCeti.GaugeModuli.handleFramingHomeomorph_apply_snd`: the comparison of framings is
  restriction to the first $`g` pairs of holonomies.
* {forward}`TauCeti.GaugeModuli.simplyConnectedSpace_handleModuli_genus_one`: for primitive
  $`\zeta`, the genus-one handle model is simply connected.

## References

* Katrin Wehrheim and Chris T. Woodward, _Floer field theory for coprime rank and degree_,
  arXiv:1601.04924, §3.4 (Theorem 3.4.3 and Lemma 3.4.5).
-/

public section

namespace TauCeti

namespace GaugeModuli

section HandleModuli

variable {r : ℕ} {ζ : ℂ} {g : ℕ}

/-- *The one-handle model.* For a rank {lean}`r`, a scalar {lean}`ζ` and a genus {lean}`g`, the
orbit space of $`\operatorname{relationSet}(r, \zeta, g) \times \operatorname{SU}(r)` under
simultaneous conjugation, with the quotient topology. A point $`[x, C]` records the holonomies $`x`
of the incoming genus-{lean}`g` surface and the holonomy $`C` around the core of a one-handle
attached to it. -/
abbrev handleModuli (r : ℕ) (ζ : ℂ) (g : ℕ) : Type :=
  MulAction.orbitRel.Quotient (ConjAct (Matrix.specialUnitaryGroup (Fin r) ℂ))
    (relationSet r ζ g × Matrix.specialUnitaryGroup (Fin r) ℂ)

/-- Two points of $`\operatorname{relationSet}(r, \zeta, g) \times \operatorname{SU}(r)` have the
same class in {lean}`handleModuli r ζ g` if and only if they are simultaneously conjugate by some
$`u \in \operatorname{SU}(r)`. -/
theorem quotient_mk_handleModuli_eq_iff
    (p q : relationSet r ζ g × Matrix.specialUnitaryGroup (Fin r) ℂ) :
    (Quotient.mk _ p : handleModuli r ζ g) = Quotient.mk _ q ↔
      ∃ u : Matrix.specialUnitaryGroup (Fin r) ℂ, ConjAct.toConjAct u • p = q := by
  rw [MulAction.quotientMk_eq_quotientMk_iff_exists_smul_eq]
  exact ⟨fun ⟨u, hu⟩ => ⟨ConjAct.ofConjAct u, hu⟩, fun ⟨u, hu⟩ => ⟨ConjAct.toConjAct u, hu⟩⟩

/-- For a primitive {lean}`r`-th root of unity {lean}`ζ`, two points of the handle model over the
same tuple {lean}`x` coincide exactly when their handle holonomies agree: the stabilizer of
{lean}`x` is central, so it fixes {lean}`C`. -/
theorem quotient_mk_handleModuli_eq_iff_of_isPrimitiveRoot (hζ : IsPrimitiveRoot ζ r)
    (x : relationSet r ζ g) (C C' : Matrix.specialUnitaryGroup (Fin r) ℂ) :
    (Quotient.mk _ (x, C) : handleModuli r ζ g) = Quotient.mk _ (x, C') ↔ C = C' := by
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  obtain ⟨u, hu⟩ := (quotient_mk_handleModuli_eq_iff _ _).1 h
  have hx : ConjAct.toConjAct u • x = x := congrArg Prod.fst hu
  rw [conjAct_smul_relationSet_eq_self_iff hζ] at hx
  have hC : ConjAct.toConjAct u • C = C :=
    (ConjAct.toConjAct_smul_eq_self_iff u C).2 (Subgroup.mem_center_iff.1 hx C).symm
  rw [← hC]
  exact congrArg Prod.snd hu

/-- *Extension of a tuple across a one-handle.* The conjugation-equivariant map
$`(x, C) \mapsto (x, (C, 1))` from
$`\operatorname{relationSet}(r, \zeta, g) \times \operatorname{SU}(r)` to
{lean}`relationSet r ζ (g + 1)`, appending the holonomies $`(C, 1)` of a one-handle; it preserves
the twisted relation since $`[C, 1] = 1`. -/
def handleExtend (r : ℕ) (ζ : ℂ) (g : ℕ) :
    relationSet r ζ g × Matrix.specialUnitaryGroup (Fin r) ℂ →[ConjAct
      (Matrix.specialUnitaryGroup (Fin r) ℂ)] relationSet r ζ (g + 1) where
  toFun p := ⟨Fin.snoc p.1.val (p.2, 1), (snoc_mem_relationSet_iff (Commute.one_right _)).2
    p.1.property⟩
  map_smul' u p := Subtype.ext <| funext fun i => by
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp

/-- {name}`handleExtend` appends the holonomies $`(C, 1)` to the tuple $`x`. -/
@[simp]
theorem coe_handleExtend_apply (p : relationSet r ζ g × Matrix.specialUnitaryGroup (Fin r) ℂ) :
    (handleExtend r ζ g p : Fin (g + 1) → Matrix.specialUnitaryGroup (Fin r) ℂ ×
      Matrix.specialUnitaryGroup (Fin r) ℂ) = Fin.snoc p.1.val (p.2, 1) :=
  (rfl)

/-- {name}`handleExtend` is injective: the appended pair records the handle holonomy $`C`. -/
theorem handleExtend_injective : Function.Injective (handleExtend r ζ g) := by
  rintro ⟨x, C⟩ ⟨y, D⟩ h
  have h' := congrArg Subtype.val h
  rw [coe_handleExtend_apply, coe_handleExtend_apply] at h'
  obtain ⟨hxy, hCD⟩ := Fin.snoc_injective2 h'
  exact Prod.ext (Subtype.ext hxy) (congrArg Prod.fst hCD)

/-- {name}`handleExtend` is continuous. -/
theorem continuous_handleExtend : Continuous (handleExtend r ζ g) := by
  refine continuous_induced_rng.2 ?_
  have : Continuous fun p : relationSet r ζ g × Matrix.specialUnitaryGroup (Fin r) ℂ =>
      (Fin.snoc p.1.val (p.2, 1) : Fin (g + 1) → Matrix.specialUnitaryGroup (Fin r) ℂ ×
        Matrix.specialUnitaryGroup (Fin r) ℂ) :=
    Continuous.finSnoc (A := fun _ => Matrix.specialUnitaryGroup (Fin r) ℂ ×
      Matrix.specialUnitaryGroup (Fin r) ℂ) (continuous_subtypeVal.comp continuous_fst)
      (continuous_snd.prodMk continuous_const)
  exact this.congr fun p => (coe_handleExtend_apply p).symm

/-- The image of {name}`handleExtend` consists of the tuples of genus $`g + 1` whose last holonomy
$`B_{g+1}` is $`1`. -/
theorem range_handleExtend :
    Set.range (handleExtend r ζ g) = {y | (y.val (Fin.last g)).2 = 1} := by
  ext y
  refine ⟨?_, fun hy => ?_⟩
  · rintro ⟨p, rfl⟩
    simp
  · have hlast : y.val (Fin.last g) = ((y.val (Fin.last g)).1, 1) := Prod.ext rfl hy
    have hy' : (Fin.snoc (Fin.init y.val) ((y.val (Fin.last g)).1, 1) :
        Fin (g + 1) → _) = y.val := by
      rw [← hlast, Fin.snoc_init_self]
    have hmem : Fin.init y.val ∈ relationSet r ζ g := by
      rw [← snoc_mem_relationSet_iff (a := ((y.val (Fin.last g)).1, 1)) (Commute.one_right _), hy']
      exact y.property
    exact ⟨(⟨Fin.init y.val, hmem⟩, (y.val (Fin.last g)).1), Subtype.ext hy'⟩

/-- *The incoming end map* $`[x, C] \mapsto [x]` from the handle model to the representation model
of the incoming genus-{lean}`g` surface. -/
def handleModuliIncoming (r : ℕ) (ζ : ℂ) (g : ℕ) :
    handleModuli r ζ g → relationModuli r ζ g :=
  (MulActionHom.fst (ConjAct (Matrix.specialUnitaryGroup (Fin r) ℂ)) (relationSet r ζ g)
    (Matrix.specialUnitaryGroup (Fin r) ℂ)).orbitRelQuotientMap

/-- *The outgoing end map* $`[x, C] \mapsto [x, (C, 1)]` from the handle model to the representation
model of the outgoing genus-$`(g + 1)` surface. -/
def handleModuliOutgoing (r : ℕ) (ζ : ℂ) (g : ℕ) :
    handleModuli r ζ g → relationModuli r ζ (g + 1) :=
  (handleExtend r ζ g).orbitRelQuotientMap

/-- The incoming end map sends $`[x, C]` to $`[x]`. -/
@[simp]
theorem handleModuliIncoming_mk
    (p : relationSet r ζ g × Matrix.specialUnitaryGroup (Fin r) ℂ) :
    handleModuliIncoming r ζ g (Quotient.mk _ p) = Quotient.mk _ p.1 :=
  MulActionHom.orbitRelQuotientMap_mk _ p

/-- The outgoing end map sends $`[x, C]` to $`[x, (C, 1)]`. -/
@[simp]
theorem handleModuliOutgoing_mk
    (p : relationSet r ζ g × Matrix.specialUnitaryGroup (Fin r) ℂ) :
    handleModuliOutgoing r ζ g (Quotient.mk _ p) = Quotient.mk _ (handleExtend r ζ g p) :=
  MulActionHom.orbitRelQuotientMap_mk _ p

/-- The incoming end map is continuous. -/
theorem continuous_handleModuliIncoming : Continuous (handleModuliIncoming r ζ g) :=
  MulActionHom.continuous_orbitRelQuotientMap _ continuous_fst

/-- The outgoing end map is continuous. -/
theorem continuous_handleModuliOutgoing : Continuous (handleModuliOutgoing r ζ g) :=
  MulActionHom.continuous_orbitRelQuotientMap _ continuous_handleExtend

/-- Every class of the incoming surface extends across the handle, for instance with handle
holonomy $`C = 1`. -/
theorem handleModuliIncoming_surjective : Function.Surjective (handleModuliIncoming r ζ g) := by
  rintro ⟨x⟩
  exact ⟨Quotient.mk _ (x, 1), handleModuliIncoming_mk _⟩

/-- The outgoing end map is injective, for every {lean}`ζ`: a conjugation carrying $`(x, (C, 1))` to
$`(x', (C', 1))` carries $`(x, C)` to $`(x', C')`. -/
theorem handleModuliOutgoing_injective : Function.Injective (handleModuliOutgoing r ζ g) :=
  MulActionHom.orbitRelQuotientMap_injective _ handleExtend_injective Function.surjective_id

/-- The image of the outgoing end map consists of the classes of the tuples of genus $`g + 1`
whose last holonomy $`B_{g+1}` is $`1`. -/
theorem range_handleModuliOutgoing :
    Set.range (handleModuliOutgoing r ζ g) =
      Quotient.mk _ '' {y : relationSet r ζ (g + 1) | (y.val (Fin.last g)).2 = 1} := by
  rw [handleModuliOutgoing, MulActionHom.range_orbitRelQuotientMap, range_handleExtend]

/-- The handle model is Hausdorff, since it injects continuously into the Hausdorff
representation model of the outgoing surface. -/
instance instT2SpaceHandleModuli : T2Space (handleModuli r ζ g) :=
  .of_injective_continuous handleModuliOutgoing_injective continuous_handleModuliOutgoing

/-- *The outgoing end map is a closed embedding*, for every {lean}`ζ`: it is a continuous injection
of a compact space into a Hausdorff one. -/
theorem isClosedEmbedding_handleModuliOutgoing :
    Topology.IsClosedEmbedding (handleModuliOutgoing r ζ g) :=
  continuous_handleModuliOutgoing.isClosedEmbedding handleModuliOutgoing_injective

/-- *The handle correspondence is embedded.* The pair of end maps
$`[x, C] \mapsto ([x], [x, (C, 1)])` is a closed embedding of the handle model into the product of
the representation models of the incoming and outgoing surfaces. -/
theorem isClosedEmbedding_handleModuliIncoming_prodMk_outgoing :
    Topology.IsClosedEmbedding
      (fun q => (handleModuliIncoming r ζ g q, handleModuliOutgoing r ζ g q)) :=
  (continuous_handleModuliIncoming.prodMk continuous_handleModuliOutgoing).isClosedEmbedding
    fun _ _ h => handleModuliOutgoing_injective (congrArg Prod.snd h)

/-- Every point of the handle model over the class of {lean}`x` is represented with incoming
holonomies exactly {lean}`x`. -/
theorem exists_quotient_mk_eq_of_handleModuliIncoming_eq {q : handleModuli r ζ g}
    {x : relationSet r ζ g} (hq : handleModuliIncoming r ζ g q = Quotient.mk _ x) :
    ∃ C : Matrix.specialUnitaryGroup (Fin r) ℂ, Quotient.mk _ (x, C) = q := by
  induction q using Quotient.inductionOn with
  | h p =>
    rw [handleModuliIncoming_mk] at hq
    obtain ⟨u, hu⟩ := (quotient_mk_relationModuli_eq_iff p.1 x).1 hq
    refine ⟨ConjAct.toConjAct u • p.2,
      ((quotient_mk_handleModuli_eq_iff p (x, ConjAct.toConjAct u • p.2)).2 ⟨u, ?_⟩).symm⟩
    rw [Prod.smul_def]
    exact Prod.ext (Subtype.ext (by rw [coe_conjAct_smul_relationSet]; exact hu)) rfl

/-- *The fibres of the incoming end map.* For a primitive {lean}`r`-th root of unity {lean}`ζ` and a
tuple {forward_lean}`x ∈ relationSet r ζ g`, the map $`C \mapsto [x, C]` is a homeomorphism from
$`\operatorname{SU}(r)` onto the fibre of {name}`handleModuliIncoming` over the class of {lean}`x`.
-/
noncomputable def handleModuliFiberHomeomorph (hζ : IsPrimitiveRoot ζ r)
    (x : relationSet r ζ g) :
    Matrix.specialUnitaryGroup (Fin r) ℂ ≃ₜ
      (handleModuliIncoming r ζ g ⁻¹' {Quotient.mk _ x} : Set (handleModuli r ζ g)) :=
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (fun C => ⟨Quotient.mk _ (x, C), handleModuliIncoming_mk _⟩)
      ⟨fun C C' h => (quotient_mk_handleModuli_eq_iff_of_isPrimitiveRoot hζ x C C').1
        (congrArg Subtype.val h), fun q => by
        obtain ⟨C, hC⟩ := exists_quotient_mk_eq_of_handleModuliIncoming_eq
          (Set.mem_singleton_iff.1 (Set.mem_preimage.1 q.property))
        exact ⟨C, Subtype.ext hC⟩⟩)
    ((continuous_quot_mk.comp (continuous_const.prodMk continuous_id)).subtype_mk _)

/-- {name}`handleModuliFiberHomeomorph` sends {lean}`C` to $`[x, C]`. -/
@[simp]
theorem coe_handleModuliFiberHomeomorph_apply (hζ : IsPrimitiveRoot ζ r)
    (x : relationSet r ζ g) (C : Matrix.specialUnitaryGroup (Fin r) ℂ) :
    (handleModuliFiberHomeomorph hζ x C : handleModuli r ζ g) = Quotient.mk _ (x, C) :=
  (rfl)

end HandleModuli

section Framings

variable {r : ℕ} {ζ : ℂ} {g : ℕ}

/-- *The outgoing framings over the handle model.* The pullback along {name}`handleModuliOutgoing`
of the orbit map {lean}`relationSet r ζ (g + 1) → relationModuli r ζ (g + 1)` is homeomorphic to
$`\operatorname{relationSet}(r, \zeta, g) \times \operatorname{SU}(r)`, through
$`p \mapsto ([p], \operatorname{handleExtend}(p))`, for every {lean}`ζ`. -/
noncomputable def handleOutgoingFramingHomeomorph (r : ℕ) (ζ : ℂ) (g : ℕ) :
    relationSet r ζ g × Matrix.specialUnitaryGroup (Fin r) ℂ ≃ₜ
      {p : handleModuli r ζ g × relationSet r ζ (g + 1) //
        handleModuliOutgoing r ζ g p.1 = Quotient.mk _ p.2} :=
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (fun p => ⟨(Quotient.mk _ p, handleExtend r ζ g p),
      handleModuliOutgoing_mk p⟩)
      ⟨fun p p' h => handleExtend_injective (congrArg (fun z => z.val.2) h), by
        rintro ⟨⟨ℓ, y⟩, hℓ⟩
        induction ℓ using Quotient.inductionOn with
        | h p =>
          rw [handleModuliOutgoing_mk, quotient_mk_relationModuli_eq_iff] at hℓ
          obtain ⟨u, hu⟩ := hℓ
          refine ⟨ConjAct.toConjAct u • p, Subtype.ext (Prod.ext ?_ ?_)⟩
          · exact ((quotient_mk_handleModuli_eq_iff _ _).2 ⟨u, rfl⟩).symm
          · refine Subtype.ext ?_
            dsimp only
            rw [map_smulₛₗ, coe_conjAct_smul_relationSet, id_eq]
            exact hu⟩)
    (((continuous_quot_mk.prodMk continuous_handleExtend)).subtype_mk _)

/-- {name}`handleOutgoingFramingHomeomorph` sends {lean}`p` to
{forward_lean}`([p], handleExtend p)`. -/
@[simp]
theorem coe_handleOutgoingFramingHomeomorph_apply
    (p : relationSet r ζ g × Matrix.specialUnitaryGroup (Fin r) ℂ) :
    (handleOutgoingFramingHomeomorph r ζ g p : handleModuli r ζ g × relationSet r ζ (g + 1)) =
      (Quotient.mk _ p, handleExtend r ζ g p) :=
  (rfl)

/-- *The incoming framings over the handle model.* For a primitive {lean}`r`-th root of unity
{lean}`ζ`, the pullback along {name}`handleModuliIncoming` of the orbit map
{lean}`relationSet r ζ g → relationModuli r ζ g` is homeomorphic to
$`\operatorname{relationSet}(r, \zeta, g) \times \operatorname{SU}(r)`, through
$`p = (x, C) \mapsto ([p], x)`. -/
noncomputable def handleIncomingFramingHomeomorph (hζ : IsPrimitiveRoot ζ r) :
    relationSet r ζ g × Matrix.specialUnitaryGroup (Fin r) ℂ ≃ₜ
      {p : handleModuli r ζ g × relationSet r ζ g //
        handleModuliIncoming r ζ g p.1 = Quotient.mk _ p.2} :=
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (fun p => ⟨(Quotient.mk _ p, p.1), handleModuliIncoming_mk p⟩)
      ⟨by
        rintro ⟨x, C⟩ ⟨x', C'⟩ h
        obtain ⟨hq, rfl⟩ := Prod.ext_iff.1 (congrArg Subtype.val h)
        exact Prod.ext rfl ((quotient_mk_handleModuli_eq_iff_of_isPrimitiveRoot hζ x C C').1 hq),
        by
        rintro ⟨⟨ℓ, x⟩, hℓ⟩
        obtain ⟨C, hC⟩ := exists_quotient_mk_eq_of_handleModuliIncoming_eq hℓ
        exact ⟨(x, C), Subtype.ext (Prod.ext hC rfl)⟩⟩)
    ((continuous_quot_mk.prodMk continuous_fst).subtype_mk _)

/-- {name}`handleIncomingFramingHomeomorph` sends {lean}`p` to {lean}`([p], p.1)`. -/
@[simp]
theorem coe_handleIncomingFramingHomeomorph_apply (hζ : IsPrimitiveRoot ζ r)
    (p : relationSet r ζ g × Matrix.specialUnitaryGroup (Fin r) ℂ) :
    (handleIncomingFramingHomeomorph hζ p : handleModuli r ζ g × relationSet r ζ g) =
      (Quotient.mk _ p, p.1) :=
  (rfl)

/-- *Comparison of the framings at the two ends.* For a primitive {lean}`r`-th root of unity
{lean}`ζ`, the pullbacks of the orbit maps of the two end surfaces along the end maps of the handle
model are homeomorphic over {lean}`handleModuli r ζ g`: a framing $`y` of the outgoing class goes to
its first {lean}`g` pairs of holonomies {forward_lean}`Fin.init y`
({forward}`TauCeti.GaugeModuli.handleFramingHomeomorph_apply_snd`). -/
noncomputable def handleFramingHomeomorph (hζ : IsPrimitiveRoot ζ r) :
    {p : handleModuli r ζ g × relationSet r ζ (g + 1) //
        handleModuliOutgoing r ζ g p.1 = Quotient.mk _ p.2} ≃ₜ
      {p : handleModuli r ζ g × relationSet r ζ g //
        handleModuliIncoming r ζ g p.1 = Quotient.mk _ p.2} :=
  (handleOutgoingFramingHomeomorph r ζ g).symm.trans (handleIncomingFramingHomeomorph hζ)

/-- The comparison of framings is the identity on the point of the handle model. -/
@[simp]
theorem handleFramingHomeomorph_apply_fst (hζ : IsPrimitiveRoot ζ r)
    (p : {p : handleModuli r ζ g × relationSet r ζ (g + 1) //
      handleModuliOutgoing r ζ g p.1 = Quotient.mk _ p.2}) :
    (handleFramingHomeomorph hζ p).val.1 = p.val.1 := by
  obtain ⟨q, rfl⟩ := (handleOutgoingFramingHomeomorph r ζ g).surjective p
  simp [handleFramingHomeomorph]

/-- The comparison of framings restricts an outgoing framing to its first {lean}`g` pairs of
holonomies. -/
@[simp]
theorem handleFramingHomeomorph_apply_snd (hζ : IsPrimitiveRoot ζ r)
    (p : {p : handleModuli r ζ g × relationSet r ζ (g + 1) //
      handleModuliOutgoing r ζ g p.1 = Quotient.mk _ p.2}) :
    ((handleFramingHomeomorph hζ p).val.2 : Fin g → Matrix.specialUnitaryGroup (Fin r) ℂ ×
      Matrix.specialUnitaryGroup (Fin r) ℂ) = Fin.init p.val.2.val := by
  obtain ⟨q, rfl⟩ := (handleOutgoingFramingHomeomorph r ζ g).surjective p
  simp [handleFramingHomeomorph]

end Framings

section GenusOne

variable {r : ℕ} {ζ : ℂ}

/-- *The genus-one handle model is $`\operatorname{SU}(r)`.* For a primitive {lean}`r`-th root of
unity {lean}`ζ` and any basepoint {forward_lean}`x₀ ∈ relationSet r ζ 1`, the map
$`C \mapsto [x_0, C]` is a homeomorphism from $`\operatorname{SU}(r)` onto the handle model
{lean}`handleModuli r ζ 1`. Since the torus moduli {lean}`relationModuli r ζ 1` is a point, the
handle model is a single fibre of the incoming end map; for $`r = 2` it is the three-sphere
$`\operatorname{SU}(2)`, embedded by the outgoing end map in the genus-two moduli. -/
noncomputable def handleModuliGenusOneHomeomorph (hζ : IsPrimitiveRoot ζ r)
    (x₀ : relationSet r ζ 1) :
    Matrix.specialUnitaryGroup (Fin r) ℂ ≃ₜ handleModuli r ζ 1 :=
  have : Subsingleton (relationModuli r ζ 1) := subsingleton_relationModuli_genus_one r ζ hζ
  (handleModuliFiberHomeomorph hζ x₀).trans <|
    (Homeomorph.setCongr (Set.eq_univ_of_forall fun _ => Subsingleton.elim _ _)).trans
      (Homeomorph.Set.univ _)

/-- {name}`handleModuliGenusOneHomeomorph` sends {lean}`C` to $`[x_0, C]`. -/
@[simp]
theorem handleModuliGenusOneHomeomorph_apply (hζ : IsPrimitiveRoot ζ r)
    (x₀ : relationSet r ζ 1) (C : Matrix.specialUnitaryGroup (Fin r) ℂ) :
    handleModuliGenusOneHomeomorph hζ x₀ C = Quotient.mk _ (x₀, C) :=
  (rfl)

/-- *The genus-one handle model is simply connected.* For a primitive {lean}`r`-th root of unity
{lean}`ζ`, the handle model {lean}`handleModuli r ζ 1` is homeomorphic to $`\operatorname{SU}(r)`
({name}`TauCeti.GaugeModuli.handleModuliGenusOneHomeomorph`), which is simply connected. So the
correspondence of a one-handle attached to the torus is simply connected; for $`r = 2` it is the
three-sphere $`\operatorname{SU}(2)`. -/
theorem simplyConnectedSpace_handleModuli_genus_one (hζ : IsPrimitiveRoot ζ r) :
    SimplyConnectedSpace (handleModuli r ζ 1) := by
  obtain ⟨q⟩ := nonempty_relationModuli_genus_one r ζ hζ
  obtain ⟨x₀, -⟩ := Quotient.exists_rep q
  exact (handleModuliGenusOneHomeomorph hζ x₀).symm.toHomotopyEquiv.simplyConnectedSpace

end GenusOne

end GaugeModuli

end TauCeti
