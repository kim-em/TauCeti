/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.ConjAct
public import Mathlib.Algebra.Group.Subgroup.Pointwise
public import Mathlib.Algebra.GroupWithZero.Action.End
public import Mathlib.Data.ZMod.Defs
import Mathlib.Algebra.Group.Subgroup.Actions
import TauCeti.Data.ZMod.MonoidHomEquiv
import Mathlib.Tactic.Group
import scripts.DocRoles

set_option doc.verso true

/-!
# Conjugation of homomorphisms and subgroups

A normal subgroup $`N` of $`G` carries the conjugation action {name}`MulAut.conjNormal` of the whole
of $`G`. Its kernel is the centralizer of $`N`, and it carries $`N` itself onto the inner
automorphisms of $`N`. Conjugation by an element of $`N` itself is inner, so a monoid homomorphism
$`\psi \colon N \to M` to a _commutative_ monoid cannot see it: conjugate elements of $`N` have the
same image in $`M`.

Dually, conjugation by $`c` cannot move an element commuting with $`c`, so such an element lies
in $`c H c^{-1}` exactly when it lies in $`H`; a _central_ element of $`H` lies in every conjugate.

A conjugate $`g \Gamma g^{-1}` sees $`g` only modulo the normalizer of $`\Gamma` on the right, and
multiplying $`g` on the left by an element of the normalizer of $`\Gamma_1` conjugates the relative
stabilizer $`g \Gamma_2 g^{-1} \cap \Gamma_1` by that element.
{module -checked}`TauCeti.NumberTheory.HeckeRing.StabConjugation` turns these into equivalences of
Hecke decomposition quotients.

For an action of $`G` on a type, translation by $`g` carries the orbits of a subgroup $`H` onto the
orbits of its conjugate $`g H g^{-1}`. If the action is faithful, a point stabilizer acts faithfully
by conjugation on every transitive normal subgroup. The stabilizer of $`g \cdot a` in a normal
subgroup is the conjugate by $`g` of the stabilizer of $`a`.

Monoid homomorphisms into a group carry the conjugation action in their codomain. Precomposition
induces pullback on the quotient by this action, with identity and composition laws. Postcomposition
by a target homomorphism is likewise functorial on the quotient, and a source isomorphism transports
classes by pullback along its inverse. Source automorphisms act on that quotient by pullback along
their inverses. A homomorphism from the cyclic group $`\mathbb{Z}/N\mathbb{Z}` is determined by its
value at the generator, so its class is the conjugacy class of that value.

Source automorphisms already act on monoid homomorphisms themselves, by the based action
$`\varphi \cdot \rho = \rho \circ \varphi^{-1}`. It commutes with conjugation in the codomain, so
the quotient map to conjugacy classes is equivariant. An inner automorphism {name}`MulAut.conj` $`g`
acts on homomorphisms into a group by conjugation by $`(\rho g)^{-1}` in the target, and fixes
$`\rho` exactly when $`\rho g` commutes with every value of $`\rho`.

## Main statements

* {forward}`MonoidHom.instMulActionMulAut`: the based action
  $`\varphi \cdot \rho = \rho \circ \varphi^{-1}` of {name}`MulAut` $`G` on monoid homomorphisms
  from $`G` to $`K`.
* {forward}`MonoidHom.conj_smul`: an inner automorphism acts by conjugation in the target.
* {forward}`MonoidHom.conj_smul_eq_self_iff`: {name}`MulAut.conj` $`g` fixes $`\rho` iff $`\rho g`
  commutes with the image.
* {forward}`MonoidHom.forall_conj_smul_eq_self_iff`: all inner automorphisms fix $`\rho` iff the
  values of $`\rho` commute pairwise.
* {forward}`MonoidHom.ConjugacyClass`: monoid homomorphisms modulo simultaneous conjugation.
* {forward}`MonoidHom.conjugacyClass_eq_iff_isConj_mzmod`: two homomorphisms from
  $`\mathbb{Z}/N\mathbb{Z}` are conjugate exactly when their values at the generator are.
* {forward}`MonoidHom.ConjugacyClass.pullback_id` and
  {forward}`MonoidHom.ConjugacyClass.pullback_comp`: identity and composition of pullbacks.
* {forward}`MonoidHom.ConjugacyClass.postcomp`: the map of conjugacy classes induced by a target
  homomorphism, with identity and composition laws.
* {forward}`MonoidHom.ConjugacyClass.congr`: transport of conjugacy classes along a source
  isomorphism.
* {forward}`ConjAct.toConjAct_smul_eq_self_iff`: conjugation by $`u` fixes $`a` iff $`u` and $`a`
  commute.
* {forward}`ConjAct.units_smul_eq_self_iff`: conjugation by a unit $`u` of a monoid fixes $`a` iff
  $`u` and $`a` commute.
* {forward}`ConjAct.mk_eq_mk_iff_isConj`: conjugation orbits are the classes of {name}`IsConj`.
* {forward}`MonoidHom.map_conjNormal_val`: a homomorphism from a normal subgroup to a commutative
  monoid is unchanged by conjugation by an element of that subgroup.
* {forward}`MonoidHom.map_conjNormal_eq_of_inv_mul_mem`: composed with conjugation by $`g`, such a
  homomorphism depends only on the coset $`g N`.
* {forward}`MulAut.ker_conjNormal`: the kernel of conjugation on a normal subgroup is its
  centralizer.
* {forward}`MulAut.map_conjNormal_self_eq_range_conj`: conjugation carries a normal subgroup onto
  its inner automorphisms.
* {forward}`MulAut.conjNormal_pow_conjNormal_pow`: if $`x^l \in N`, conjugating by $`x^i` and then
  by $`x^j` ($`i, j` in {name}`Fin` $`l`) agrees with conjugating by $`x^{i + j}`, up to an inner
  automorphism of $`N` by a power of $`x^l`.
* {forward}`MulAut.conjNormal_conjNormal_of_mul_self_eq_one`: conjugation by $`c` with
  $`c \cdot c = 1` is an involution of every normal subgroup.
* {forward}`Subgroup.conjugationAction`: the explicit conjugation action on a normal subgroup.
* {forward}`Subgroup.inv_mul_mul_mem_conjAct_smul_iff`: conjugation preserves subgroup membership.
* {forward}`Subgroup.mem_conjAct_smul_iff`: membership in a conjugate $`g H g^{-1}`.
* {forward}`Subgroup.map_conjAct_smul`: conjugate subgroups have the same image under a homomorphism
  to a commutative group.
* {forward}`Subgroup.conjAct_smul_zpowers`: the conjugate of the cyclic subgroup generated by $`x`
  is generated by the conjugate of $`x`.
* {forward}`Subgroup.mem_conjAct_smul_iff_of_commute`: an element commuting with $`c` lies in
  $`c H c^{-1}` exactly when it lies in $`H`; in particular a central element of $`H` lies in each
  conjugate.
* {forward}`Subgroup.inclusion_conj_smul`: the inclusion of a normal subgroup into a larger normal
  subgroup commutes with conjugation.
* {forward}`Subgroup.conjAct_smul_mul_right_of_mem_normalizer`:
  $`(gh)\Gamma(gh)^{-1} = g\Gamma g^{-1}` when $`h` normalizes $`\Gamma`.
* {forward}`Subgroup.subgroupOf_conjAct_smul_mul_left_of_mem_normalizer`: left multiplication of
  $`g` by an element of the normalizer of $`\Gamma_1` conjugates $`g \Gamma_2 g^{-1} \cap \Gamma_1`.
* {forward}`TauCeti.MulAction.orbitRel_smul_smul_iff_of_conjAct_smul_eq`: $`g \cdot x` and
  $`g \cdot y` lie in the same orbit of $`g H g^{-1}` exactly when $`x` and $`y` lie in the same
  orbit of $`H`.
* {forward}`TauCeti.MulAction.orbit_smul_of_conjAct_smul_eq`: the orbit of $`g \cdot x` under
  $`g H g^{-1}` is the translate by $`g` of the orbit of $`x` under $`H`.
* {forward}`TauCeti.MulAction.stabilizer_smul_eq_conjNormal_smul`: for a normal subgroup $`N`, the
  stabilizer of $`g \cdot a` in $`N` is the conjugate by $`g` of the stabilizer of $`a` in $`N`.
* {forward}`Subgroup.stabilizer_conjNormal_injective`: in a faithful action, the conjugation map
  from a point stabilizer to {name}`MulAut` $`N` is injective for every transitive normal subgroup
  $`N`.
-/

public section

/-- An element {lean}`u` fixes {lean}`a` under conjugation if and only if {lean}`u` and {lean}`a`
commute. -/
theorem ConjAct.toConjAct_smul_eq_self_iff {G : Type*} [Group G] (u a : G) :
    ConjAct.toConjAct u • a = a ↔ Commute u a := by
  rw [ConjAct.toConjAct_smul, mul_inv_eq_iff_eq_mul, commute_iff_eq]

/-- A unit {lean}`u` of a monoid {lean}`M` fixes $`a : M` under conjugation if and only if {lean}`u`
and {lean}`a` commute in {lean}`M`. -/
theorem ConjAct.units_smul_eq_self_iff {M : Type*} [Monoid M] (u : ConjAct Mˣ) (a : M) :
    u • a = a ↔ Commute ((ConjAct.ofConjAct u : Mˣ) : M) a := by
  rw [ConjAct.units_smul_def, Units.mul_inv_eq_iff_eq_mul, commute_iff_eq]

/-- Two elements of a group lie in one orbit of the conjugation action exactly when they are
conjugate. -/
theorem ConjAct.mk_eq_mk_iff_isConj {G : Type*} [Group G] {x y : G} :
    (Quotient.mk'' x : MulAction.orbitRel.Quotient (ConjAct G) G) = Quotient.mk'' y ↔
      IsConj x y :=
  Quotient.eq''.trans (by rw [ConjAct.orbitRel_conjAct])

namespace MonoidHom

section MulAutAction

variable {G K : Type*} [Monoid G] [Monoid K]

/-- The *based action* of source automorphisms on homomorphisms,
$`\varphi \cdot \rho = \rho \circ \varphi^{-1}`. -/
instance instMulActionMulAut : MulAction (MulAut G) (G →* K) where
  smul φ ρ := ρ.comp φ.symm.toMonoidHom
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

/-- The based action is precomposition with the inverse automorphism. -/
theorem mulAut_smul_def (φ : MulAut G) (ρ : G →* K) : φ • ρ = ρ.comp φ.symm.toMonoidHom :=
  rfl

/-- The based action on values. -/
@[simp]
theorem mulAut_smul_apply (φ : MulAut G) (ρ : G →* K) (x : G) : (φ • ρ) x = ρ (φ.symm x) :=
  rfl

/-- The based action is precomposition with the group inverse of the automorphism. -/
theorem mulAut_smul_eq_comp_inv (φ : MulAut G) (ρ : G →* K) : φ • ρ = ρ.comp φ⁻¹.toMonoidHom :=
  rfl

end MulAutAction

section InnerAction

variable {G K : Type*} [Group G]

/-- An inner automorphism fixes a homomorphism exactly when the image of the conjugating element
commutes with the whole image. -/
theorem conj_smul_eq_self_iff [Monoid K] (g : G) (ρ : G →* K) :
    MulAut.conj g • ρ = ρ ↔ ∀ x : G, Commute (ρ g) (ρ x) := by
  rw [MonoidHom.ext_iff]
  refine forall_congr' fun x ↦ ?_
  -- `(MulAut.conj g • ρ) x = ρ g⁻¹ * ρ x * ρ g`. The target `K` is only a monoid, so `ρ g⁻¹` is
  -- cancelled as the inverse of the unit `ρ.toHomUnits g`.
  have h : ρ g⁻¹ = ↑(ρ.toHomUnits g)⁻¹ := by rw [← map_inv, coe_toHomUnits]
  rw [commute_iff_eq, eq_comm (a := ρ g * ρ x)]
  simp [h, mul_assoc, Units.inv_mul_eq_iff_eq_mul]

/-- All inner automorphisms fix a homomorphism exactly when its values commute pairwise. -/
theorem forall_conj_smul_eq_self_iff [Monoid K] (ρ : G →* K) :
    (∀ g : G, MulAut.conj g • ρ = ρ) ↔ ∀ a b : G, Commute (ρ a) (ρ b) := by
  simp only [conj_smul_eq_self_iff]

/-- For a commutative target, inner automorphisms act trivially on homomorphisms. -/
@[simp]
theorem conj_smul_eq_self_of_commMonoid [CommMonoid K] (g : G) (ρ : G →* K) :
    MulAut.conj g • ρ = ρ :=
  (conj_smul_eq_self_iff g ρ).mpr fun _ ↦ Commute.all _ _

/-- An inner automorphism acts on homomorphisms into a group by conjugation in the target:
{lean}`MulAut.conj g • ρ = (MulAut.conj (ρ g)⁻¹).toMonoidHom.comp ρ`. -/
theorem conj_smul [Group K] (g : G) (ρ : G →* K) :
    MulAut.conj g • ρ = (MulAut.conj (ρ g)⁻¹).toMonoidHom.comp ρ := by
  ext x
  simp [mul_assoc]

end InnerAction

section ConjugacyClass

variable {G G' K : Type*} [Monoid G] [Monoid G'] [Group K]

/-- The conjugation action on monoid homomorphisms acts in the codomain. -/
instance instConjActMulAction : MulAction (ConjAct K) (G →* K) where
  smul k ρ := (MulAut.conj (ConjAct.ofConjAct k)).toMonoidHom.comp ρ
  one_smul ρ := by
    ext x
    -- Expand the action field in its unit law before the instance is available.
    change (MulAut.conj (ConjAct.ofConjAct (1 : ConjAct K))) (ρ x) = ρ x
    simp
  mul_smul k l ρ := by
    ext x
    -- Expand both uses of the action field to compare the composed conjugating maps.
    change MulAut.conj (ConjAct.ofConjAct (k * l)) (ρ x) =
      MulAut.conj (ConjAct.ofConjAct k) (MulAut.conj (ConjAct.ofConjAct l) (ρ x))
    simp [mul_assoc]

/-- Conjugating a homomorphism is conjugating its values. -/
theorem conjAct_smul_def (k : ConjAct K) (ρ : G →* K) :
    k • ρ = (MulAut.conj (ConjAct.ofConjAct k)).toMonoidHom.comp ρ := rfl

/-- The based action of source automorphisms commutes with conjugation in the target. -/
instance instSMulCommClassMulAutConjAct : SMulCommClass (MulAut G) (ConjAct K) (G →* K) where
  smul_comm _ _ _ := rfl

/-- Monoid homomorphisms modulo simultaneous conjugation in the codomain. -/
abbrev ConjugacyClass (G K : Type*) [Monoid G] [Group K] :=
  MulAction.orbitRel.Quotient (ConjAct K) (G →* K)

/-- The conjugacy class of a homomorphism. -/
def conjugacyClass (ρ : G →* K) : ConjugacyClass G K := Quotient.mk _ ρ

/-- The orbit of a homomorphism under conjugation in the codomain is its conjugacy class. -/
theorem quotient_mk_eq_conjugacyClass (ρ : G →* K) :
    Quotient.mk (MulAction.orbitRel (ConjAct K) (G →* K)) ρ = ρ.conjugacyClass :=
  (rfl)

/-- Equality of classes is conjugacy by a single codomain element. -/
theorem conjugacyClass_eq_iff {ρ σ : G →* K} :
    ρ.conjugacyClass = σ.conjugacyClass ↔ ∃ k : K, ρ = (MulAut.conj k).toMonoidHom.comp σ := by
  rw [conjugacyClass, conjugacyClass, Quotient.eq]
  rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨ConjAct.ofConjAct k, hk.symm⟩
  · rintro ⟨k, hk⟩
    exact ⟨ConjAct.toConjAct k, by rw [conjAct_smul_def, ConjAct.ofConjAct_toConjAct, ← hk]⟩

/-- Two homomorphisms from $`\mathbb{Z}/N\mathbb{Z}` are conjugate exactly when their values at the
generator are. -/
theorem conjugacyClass_eq_iff_isConj_mzmod {N : ℕ} {ρ σ : Multiplicative (ZMod N) →* K} :
    ρ.conjugacyClass = σ.conjugacyClass ↔ IsConj (ρ (.ofAdd 1)) (σ (.ofAdd 1)) := by
  rw [conjugacyClass_eq_iff, isConj_comm, isConj_iff]
  refine ⟨fun ⟨k, hk⟩ ↦ ⟨k, by rw [hk]; simp⟩, fun ⟨k, hk⟩ ↦ ⟨k, ext_mzmod ?_⟩⟩
  simp [hk]

namespace ConjugacyClass

/-- A representative chosen from a conjugacy class has that conjugacy class. -/
@[simp]
theorem out_conjugacyClass (c : ConjugacyClass G K) :
    (Quotient.out c).conjugacyClass = c := by
  unfold conjugacyClass
  exact Quotient.out_eq c

/-- Prove a property of conjugacy classes by checking it on each representative. -/
@[elab_as_elim]
protected theorem induction_on {P : ConjugacyClass G K → Prop} (c : ConjugacyClass G K)
    (h : ∀ ρ : G →* K, P ρ.conjugacyClass) : P c :=
  Quotient.inductionOn c h

/-- Precomposition descends to a map on conjugacy classes. -/
def pullback (f : G' →* G) : ConjugacyClass G K → ConjugacyClass G' K :=
  Quotient.map (·.comp f) fun _ _ ⟨k, h⟩ ↦ ⟨k, congrArg (·.comp f) h⟩

/-- The pullback is given by precomposition on representatives. -/
@[simp]
theorem pullback_conjugacyClass (f : G' →* G) (ρ : G →* K) :
    pullback f ρ.conjugacyClass = (ρ.comp f).conjugacyClass := by
  unfold pullback conjugacyClass
  rfl

/-- Pullback along the identity leaves a conjugacy class unchanged. -/
@[simp]
theorem pullback_id (c : ConjugacyClass G K) : pullback (MonoidHom.id G) c = c := by
  refine c.induction_on fun ρ ↦ ?_
  rw [pullback_conjugacyClass, comp_id]

/-- Pullback along a composite is successive pullback in the reverse order. -/
@[simp]
theorem pullback_comp {G'' : Type*} [Monoid G''] (f : G' →* G) (g : G'' →* G')
    (c : ConjugacyClass G K) :
    pullback (f.comp g) c = pullback g (pullback f c) := by
  refine c.induction_on fun ρ ↦ ?_
  simp only [pullback_conjugacyClass, comp_assoc]

section Postcomposition

variable {L : Type*} [Group L]

/-- Postcomposition by a target homomorphism sends conjugate representations
to conjugate representations. -/
def postcomp (f : K →* L) : ConjugacyClass G K → ConjugacyClass G L :=
  Quotient.map (f.comp ·) <| by
    rintro ρ σ ⟨k, rfl⟩
    refine ⟨ConjAct.toConjAct (f (ConjAct.ofConjAct k)), ?_⟩
    ext x
    simp [conjAct_smul_def]

/-- On a representative, the map of conjugacy classes postcomposes by the target homomorphism. -/
@[simp]
theorem postcomp_conjugacyClass (f : K →* L) (ρ : G →* K) :
    postcomp f ρ.conjugacyClass = (f.comp ρ).conjugacyClass := by
  unfold postcomp conjugacyClass
  rfl

/-- Postcomposition by the identity fixes every conjugacy class. -/
@[simp]
theorem postcomp_id (c : ConjugacyClass G K) : postcomp (MonoidHom.id K) c = c := by
  refine c.induction_on fun ρ ↦ ?_
  rw [postcomp_conjugacyClass, MonoidHom.id_comp]

/-- Postcomposition along a composite agrees with successive postcomposition. -/
@[simp]
theorem postcomp_comp {L' : Type*} [Group L'] (f : K →* L) (g : L →* L')
    (c : ConjugacyClass G K) :
    postcomp (g.comp f) c = postcomp g (postcomp f c) := by
  refine c.induction_on fun ρ ↦ ?_
  simp only [postcomp_conjugacyClass, MonoidHom.comp_assoc]

/-- Postcomposition in the target commutes with pullback in the source. -/
theorem postcomp_pullback (f : K →* L) (g : G' →* G) (c : ConjugacyClass G K) :
    postcomp f (pullback g c) = pullback g (postcomp f c) := by
  refine c.induction_on fun ρ ↦ ?_
  simp only [postcomp_conjugacyClass, pullback_conjugacyClass, MonoidHom.comp_assoc]

end Postcomposition

/-- Pulling back along the inverse of an isomorphism and then along the isomorphism is the
identity. -/
theorem pullback_pullback_symm (e : G ≃* G') (c : ConjugacyClass G K) :
    pullback e.toMonoidHom (pullback e.symm.toMonoidHom c) = c := by
  rw [← pullback_comp, MulEquiv.toMonoidHom_eq_coe, MulEquiv.toMonoidHom_eq_coe,
    MulEquiv.toMonoidHom_symm_comp_toMonoidHom, pullback_id]

/-- Pulling back along an isomorphism and then along its inverse is the identity. -/
theorem pullback_symm_pullback (e : G ≃* G') (c : ConjugacyClass G' K) :
    pullback e.symm.toMonoidHom (pullback e.toMonoidHom c) = c := by
  rw [← pullback_comp, MulEquiv.toMonoidHom_eq_coe, MulEquiv.toMonoidHom_eq_coe,
    MulEquiv.toMonoidHom_comp_toMonoidHom_symm, pullback_id]

/-- An isomorphism of source monoids transports conjugacy classes by precomposition
with its inverse. -/
def congr (e : G ≃* G') : ConjugacyClass G K ≃ ConjugacyClass G' K where
  toFun := pullback e.symm.toMonoidHom
  invFun := pullback e.toMonoidHom
  left_inv := pullback_pullback_symm e
  right_inv := pullback_symm_pullback e

/-- Transport along an isomorphism evaluates by pulling back along its inverse. -/
theorem congr_apply (e : G ≃* G') (c : ConjugacyClass G K) :
    congr e c = pullback e.symm.toMonoidHom c := by
  unfold congr
  rfl

/-- On representatives, transport is precomposition with the inverse isomorphism. -/
@[simp]
theorem congr_conjugacyClass (e : G ≃* G') (ρ : G →* K) :
    congr e ρ.conjugacyClass = (ρ.comp e.symm.toMonoidHom).conjugacyClass := by
  rw [congr_apply, pullback_conjugacyClass]

/-- Identity transport fixes every conjugacy class. -/
@[simp]
theorem congr_refl : congr (K := K) (MulEquiv.refl G) = Equiv.refl _ := by
  ext c
  rw [congr_apply, MulEquiv.refl_symm, MulEquiv.toMonoidHom_eq_coe, MulEquiv.toMonoidHom_refl,
    pullback_id, Equiv.refl_apply]

/-- Transport along a composite is successive transport. -/
@[simp]
theorem congr_trans {G'' : Type*} [Monoid G''] (e : G ≃* G') (f : G' ≃* G'') :
    congr (K := K) (e.trans f) = (congr e).trans (congr f) := by
  have h : (e.trans f).symm.toMonoidHom = e.symm.toMonoidHom.comp f.symm.toMonoidHom :=
    MonoidHom.ext fun _ ↦ MulEquiv.symm_trans_apply e f _
  ext c
  rw [congr_apply, h, pullback_comp, Equiv.trans_apply, congr_apply, congr_apply]

/-- Reversing an isomorphism inverts its transport on conjugacy classes. -/
@[simp]
theorem congr_symm (e : G ≃* G') : congr (K := K) e.symm = (congr e).symm := by
  ext c
  rw [eq_comm, Equiv.symm_apply_eq, congr_apply, congr_apply, MulEquiv.symm_symm,
    pullback_symm_pullback]

/-- Postcomposition in the target commutes with transport along a source isomorphism. -/
theorem postcomp_congr {L : Type*} [Group L] (f : K →* L) (e : G ≃* G')
    (c : ConjugacyClass G K) : postcomp f (congr e c) = congr e (postcomp f c) := by
  rw [congr_apply, congr_apply, postcomp_pullback]

/-- The left action of source automorphisms on classes is precomposition by the inverse. -/
instance : MulAction (MulAut G) (ConjugacyClass G K) where
  smul φ := pullback φ.symm.toMonoidHom
  one_smul c := pullback_id c
  mul_smul φ ψ c := pullback_comp ψ.symm.toMonoidHom φ.symm.toMonoidHom c

/-- Source automorphisms act by pullback along their inverses. -/
theorem smul_def (φ : MulAut G) (c : ConjugacyClass G K) :
    φ • c = pullback φ.symm.toMonoidHom c := (rfl)

/-- The quotient map from homomorphisms to conjugacy classes is equivariant for source
automorphisms. -/
@[simp]
theorem smul_conjugacyClass (φ : MulAut G) (ρ : G →* K) :
    φ • ρ.conjugacyClass = (φ • ρ).conjugacyClass :=
  pullback_conjugacyClass _ _

/-- Postcomposition in the target commutes with the action of source automorphisms. -/
theorem postcomp_smul {L : Type*} [Group L] (f : K →* L) (φ : MulAut G)
    (c : ConjugacyClass G K) : postcomp f (φ • c) = φ • postcomp f c := by
  rw [smul_def, smul_def, postcomp_pullback]

/-- The conjugacy orbit of the trivial homomorphism is a singleton. -/
@[simp]
theorem orbit_conjugacyClass_one (H : Subgroup (MulAut G)) :
    MulAction.orbit H (1 : G →* K).conjugacyClass = {(1 : G →* K).conjugacyClass} := by
  ext c
  constructor
  · rintro ⟨φ, rfl⟩
    simp [Subgroup.smul_def, mulAut_smul_def]
  · rintro rfl
    exact MulAction.mem_orbit_self _

/-- An inner automorphism acts trivially on conjugacy classes. -/
@[simp]
theorem conj_smul {G : Type*} [Group G] (g : G) (c : ConjugacyClass G K) :
    MulAut.conj g • c = c := by
  refine c.induction_on fun ρ ↦ ?_
  rw [smul_conjugacyClass, conjugacyClass_eq_iff]
  refine ⟨(ρ g)⁻¹, ?_⟩
  ext x
  simp

/-- Transport of source groups along an inner automorphism is trivial on representation classes. -/
@[simp]
theorem congr_conj {G : Type*} [Group G] (g : G) :
    congr (K := K) (MulAut.conj g) = Equiv.refl (ConjugacyClass G K) := by
  ext c
  rw [congr_apply, ← smul_def]
  exact conj_smul g c

end ConjugacyClass

end ConjugacyClass

variable {G M : Type*} [Group G] [CommMonoid M] {N : Subgroup G} [N.Normal]

/-- *Conjugation by an element of a normal subgroup does not move a homomorphism from that
subgroup to a commutative monoid*: conjugate elements have the same image in a commutative
target. -/
@[simp]
theorem map_conjNormal_val (ψ : N →* M) (a x : N) : ψ (MulAut.conjNormal (a : G) x) = ψ x := by
  have h : IsConj x (MulAut.conjNormal (a : G) x) :=
    isConj_iff.mpr ⟨a, by rw [MulAut.conjNormal_val, MulAut.conj_apply]⟩
  exact (isConj_iff_eq.mp (ψ.map_isConj h)).symm

/-- *A homomorphism from a normal subgroup to a commutative monoid, composed with conjugation by
{lean}`g`, depends only on the coset $`g N`*: it agrees at {lean}`g` and {lean}`g₀` when
$`g_0^{-1} g \in N`. -/
theorem map_conjNormal_eq_of_inv_mul_mem (ψ : N →* M) {g₀ g : G} (h : g₀⁻¹ * g ∈ N) (x : N) :
    ψ (MulAut.conjNormal g x) = ψ (MulAut.conjNormal g₀ x) := by
  -- Write `g = g₀ a` with `a ∈ N`; conjugation by `a` does not move `ψ`.
  obtain ⟨a, rfl⟩ : ∃ a : N, g = g₀ * a := ⟨⟨g₀⁻¹ * g, h⟩, by simp⟩
  rw [map_mul, MulAut.mul_apply]
  exact (ψ.comp (MulAut.conjNormal g₀).toMonoidHom).map_conjNormal_val a x

end MonoidHom

namespace MulAut

section ConjNormal

variable {G : Type*} [Group G] (N : Subgroup G) [N.Normal]

/-- *The kernel of conjugation on a normal subgroup is its centralizer.* -/
theorem ker_conjNormal :
    (conjNormal : G →* MulAut N).ker = Subgroup.centralizer (N : Set G) := by
  ext g
  simp only [MonoidHom.mem_ker, MulEquiv.ext_iff, one_apply, Subtype.ext_iff, conjNormal_apply,
    mul_inv_eq_iff_eq_mul, Subgroup.mem_centralizer_iff, SetLike.mem_coe, Subtype.forall]
  exact forall₂_congr fun _ _ ↦ eq_comm

/-- Conjugation by an element of a normal subgroup {lean}`N` is the inner automorphism of {lean}`N`
it defines. -/
@[simp]
theorem conjNormal_comp_subtype :
    (conjNormal : G →* MulAut N).comp N.subtype = (conj : N →* MulAut N) :=
  MonoidHom.ext fun _ ↦ conjNormal_val

/-- *Conjugation carries a normal subgroup onto its inner automorphisms.* -/
theorem map_conjNormal_self_eq_range_conj :
    N.map (conjNormal : G →* MulAut N) = (conj : N →* MulAut N).range := by
  rw [← conjNormal_comp_subtype, MonoidHom.range_comp, N.range_subtype]

end ConjNormal

/-- *Powers of {lean}`x` conjugate a normal subgroup modulo $`x^l`.* If $`x^l \in N`, then for
$`i, j` in {name}`Fin` $`l` conjugation by $`x^j` followed by $`x^i` is conjugation by $`x^{i + j}`
(the sum taken in {lean}`Fin l`) followed by the inner automorphism of {lean}`N` by
$`(x^l)^{(i + j) / l}`. -/
theorem conjNormal_pow_conjNormal_pow {G : Type*} [Group G] {N : Subgroup G} [N.Normal] {l : ℕ}
    {x : G} (hx : x ^ l ∈ N) (h : N) (i j : Fin l) :
    conjNormal (x ^ (i : ℕ)) (conjNormal (x ^ (j : ℕ)) h) =
      (⟨x ^ l, hx⟩ : N) ^ (((i : ℕ) + j) / l) * conjNormal (x ^ ((i + j : Fin l) : ℕ)) h *
        ((⟨x ^ l, hx⟩ : N) ^ (((i : ℕ) + j) / l))⁻¹ := by
  apply Subtype.ext
  have hpow : x ^ (i : ℕ) * x ^ (j : ℕ) =
      (x ^ l) ^ (((i : ℕ) + j) / l) * x ^ ((i + j : Fin l) : ℕ) := by
    rw [← pow_add, ← pow_mul, ← pow_add, Fin.val_add, Nat.div_add_mod]
  simp only [Subgroup.coe_mul, InvMemClass.coe_inv, SubmonoidClass.coe_pow, conjNormal_apply]
  calc
    x ^ (i : ℕ) * (x ^ (j : ℕ) * (h : G) * (x ^ (j : ℕ))⁻¹) * (x ^ (i : ℕ))⁻¹ =
        (x ^ (i : ℕ) * x ^ (j : ℕ)) * (h : G) * (x ^ (i : ℕ) * x ^ (j : ℕ))⁻¹ := by group
    _ = ((x ^ l) ^ (((i : ℕ) + j) / l) * x ^ ((i + j : Fin l) : ℕ)) * (h : G) *
          ((x ^ l) ^ (((i : ℕ) + j) / l) * x ^ ((i + j : Fin l) : ℕ))⁻¹ := by rw [hpow]
    _ = (x ^ l) ^ (((i : ℕ) + j) / l) * (x ^ ((i + j : Fin l) : ℕ) * (h : G) *
          (x ^ ((i + j : Fin l) : ℕ))⁻¹) * ((x ^ l) ^ (((i : ℕ) + j) / l))⁻¹ := by group

/-- Conjugating a normal subgroup twice by an element {lean}`c` with $`c \cdot c = 1` is the
identity. -/
theorem conjNormal_conjNormal_of_mul_self_eq_one {G : Type*} [Group G] {N : Subgroup G}
    [N.Normal] {c : G} (hc : c * c = 1) (h : N) : conjNormal c (conjNormal c h) = h := by
  rw [← mul_apply, ← map_mul, hc, map_one, one_apply]

end MulAut

namespace Subgroup

open scoped Pointwise

section ConjugationAction

open scoped IsMulCommutative

variable {G : Type*} [Group G] (N : Subgroup G) [N.Normal]

/-- Conjugation by the ambient group on a normal subgroup. -/
@[instance_reducible]
def conjugationAction : MulDistribMulAction G N :=
  MulDistribMulAction.compHom N (MulAut.conjNormal (H := N))

attribute [local instance] conjugationAction

@[simp]
theorem coe_conjugationAction_smul (g : G) (n : N) :
    ((g • n : N) : G) = g * n * g⁻¹ := (rfl)

variable {N} [IsMulCommutative N]

/-- Conjugation by an element of an abelian normal subgroup is trivial on that subgroup. -/
@[simp]
theorem conjugationAction_coe_smul (n m : N) : (n : G) • m = m := by
  apply Subtype.ext
  rw [coe_conjugationAction_smul, ← coe_mul, ← coe_inv, ← coe_mul]
  simp

end ConjugationAction

/-- Conjugating an element and a subgroup by the same inverse preserves membership. -/
@[simp]
theorem inv_mul_mul_mem_conjAct_smul_iff {G : Type*} [Group G] (g x : G) (H : Subgroup G) :
    g⁻¹ * x * g ∈ (ConjAct.toConjAct g)⁻¹ • H ↔ x ∈ H := by
  simpa only [← ConjAct.toConjAct_inv, ConjAct.toConjAct_smul, inv_inv] using
    (smul_mem_pointwise_smul_iff (a := (ConjAct.toConjAct g)⁻¹) (S := H) (x := x))

/-- An element lies in the conjugate $`g H g^{-1}` iff conjugating it back by {lean}`g` lands in
{lean}`H`. -/
theorem mem_conjAct_smul_iff {G : Type*} [Group G] {H : Subgroup G} {g x : G} :
    x ∈ ConjAct.toConjAct g • H ↔ g⁻¹ * x * g ∈ H := by
  rw [mem_pointwise_smul_iff_inv_smul_mem, ← ConjAct.toConjAct_inv, ConjAct.toConjAct_smul,
    inv_inv]

/-- *An element commuting with {lean}`c` lies in the conjugate $`c H c^{-1}` exactly when it lies in
{lean}`H`*, since conjugation by {lean}`c` fixes it. In particular a central element of {lean}`H`
lies in each of its conjugates. -/
theorem mem_conjAct_smul_iff_of_commute {G : Type*} [Group G] {H : Subgroup G} {c z : G}
    (hz : Commute c z) : z ∈ ConjAct.toConjAct c • H ↔ z ∈ H := by
  rw [mem_conjAct_smul_iff, hz.inv_mul_cancel]

/-- *Conjugation does not change the image in a commutative group*: for a homomorphism {lean}`f` to
a commutative group, the conjugate $`g H g^{-1}` has the same image as {lean}`H`, since
$`f(g x g^{-1}) = f(x)`. For instance, conjugate subgroups of $`\operatorname{GL}_n(R)` have the
same determinant image. -/
@[simp]
theorem map_conjAct_smul {G M : Type*} [Group G] [CommGroup M] (H : Subgroup G) (f : G →* M)
    (g : ConjAct G) : (g • H).map f = H.map f := by
  ext y
  simp only [mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [mem_pointwise_smul_iff_inv_smul_mem] at hx
    exact ⟨_, hx, by simp [ConjAct.smul_def]⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨g • x, smul_mem_pointwise_smul _ _ _ hx, by simp [ConjAct.smul_def, mul_inv_cancel_comm]⟩

/-- The conjugate $`g \langle x\rangle g^{-1}` of a cyclic subgroup is the cyclic subgroup generated
by the conjugate $`g x g^{-1}`. -/
theorem conjAct_smul_zpowers {G : Type*} [Group G] (g x : G) :
    ConjAct.toConjAct g • zpowers x = zpowers (g * x * g⁻¹) := by
  rw [pointwise_smul_def]
  exact MonoidHom.map_zpowers (MulAut.conj g).toMonoidHom x

/-- The inclusion of a normal subgroup {lean}`H` into a larger normal subgroup {lean}`K` commutes
with the conjugation actions of {lean}`ConjAct G` on {lean}`H` and on {lean}`K`. -/
theorem inclusion_conj_smul {G : Type*} [Group G] {H K : Subgroup G} [H.Normal] [K.Normal]
    (h : H ≤ K) (g : ConjAct G) (x : H) : inclusion h (g • x) = g • inclusion h x :=
  Subtype.ext <| by
    rw [coe_inclusion, ConjAct.Subgroup.val_conj_smul, ConjAct.Subgroup.val_conj_smul,
      coe_inclusion]

/-- Conjugation only sees {lean}`g` modulo the normalizer on the right:
$`(gh)\Gamma(gh)^{-1} = g\Gamma g^{-1}` whenever {lean}`h` normalizes {lean}`Γ`. Membership in
{lean}`Γ` itself is the special case {name}`Subgroup.le_normalizer`. -/
theorem conjAct_smul_mul_right_of_mem_normalizer {G : Type*} [Group G] (Γ : Subgroup G) (g : G)
    {h : G} (hh : h ∈ normalizer Γ) :
    ConjAct.toConjAct (g * h) • Γ = ConjAct.toConjAct g • Γ := by
  rw [map_mul, ← smul_smul, conjAct_pointwise_smul_eq_self hh]

/-- Left multiplication of the base point by anything normalizing {lean}`Γ₁` conjugates the
stabilizer by it: $`x` stabilizes $`hg` exactly when $`h^{-1}xh` stabilizes {lean}`g`. Membership in
{lean}`Γ₁` itself is the special case {name}`Subgroup.le_normalizer`.

The conjugating automorphism of {lean}`↥Γ₁` is {name}`Subgroup.normalizerMonoidHom`, which is
defined for exactly this: {lean}`MulAut.conj h` would need {lean}`h` to be an element of {lean}`Γ₁`.
-/
theorem subgroupOf_conjAct_smul_mul_left_of_mem_normalizer {G : Type*} [Group G]
    (Γ₁ Γ₂ : Subgroup G) (g : G) (h : normalizer (Γ₁ : Set G)) :
    (ConjAct.toConjAct ((h : G) * g) • Γ₂).subgroupOf Γ₁ =
      ((ConjAct.toConjAct g • Γ₂).subgroupOf Γ₁).map
        (Γ₁.normalizerMonoidHom h).toMonoidHom := by
  ext x
  rw [mem_map_equiv]
  simp only [mem_subgroupOf, mem_pointwise_smul_iff_inv_smul_mem, ConjAct.smul_def, map_inv,
    ConjAct.ofConjAct_toConjAct, inv_inv, normalizerMonoidHom_apply_symm_apply_coe]
  -- Both sides are membership of the *same* element of `Γ₂`, written with different
  -- bracketing: `(hg)⁻¹x(hg)` versus `g⁻¹(h⁻¹xh)g`. Reassociating proves that identity; the
  -- `iff` is then congruence along it, so no rewriting has to find a redex.
  exact iff_of_eq (congrArg (· ∈ Γ₂) (by simp only [mul_inv_rev, mul_assoc]))

end Subgroup

namespace TauCeti.MulAction

open scoped Pointwise

/-- *Orbits of conjugate subgroups correspond under translation*: if {lean}`H'` is the conjugate
$`g H g^{-1}` of {lean}`H`, then $`g \cdot x` and $`g \cdot y` lie in the same {lean}`H'`-orbit
exactly when {lean}`x` and {lean}`y` lie in the same {lean}`H`-orbit. -/
theorem orbitRel_smul_smul_iff_of_conjAct_smul_eq {G X : Type*} [Group G] [MulAction G X]
    {H H' : Subgroup G} {g : G} (h : ConjAct.toConjAct g • H = H') (x y : X) :
    _root_.MulAction.orbitRel H' X (g • x) (g • y) ↔ _root_.MulAction.orbitRel H X x y := by
  subst h
  simp only [_root_.MulAction.orbitRel_apply, _root_.MulAction.mem_orbit_iff, Subtype.exists,
    Subgroup.mk_smul, Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← ConjAct.toConjAct_inv,
    ConjAct.toConjAct_smul, inv_inv]
  refine ⟨fun ⟨k, hk, hkx⟩ ↦ ⟨g⁻¹ * k * g, hk, ?_⟩, fun ⟨k, hk, hkx⟩ ↦ ⟨g * k * g⁻¹, ?_, ?_⟩⟩
  · rw [mul_smul, mul_smul, hkx, inv_smul_smul]
  · simpa [mul_assoc] using hk
  · rw [mul_smul, mul_smul, inv_smul_smul, hkx]

/-- *Orbits of conjugate subgroups are translates*: if {lean}`H'` is the conjugate $`g H g^{-1}` of
{lean}`H`, then the {lean}`H'`-orbit of $`g \cdot x` is the translate by {lean}`g` of the
{lean}`H`-orbit of {lean}`x`. -/
theorem orbit_smul_of_conjAct_smul_eq {G X : Type*} [Group G] [MulAction G X]
    {H H' : Subgroup G} {g : G} (h : ConjAct.toConjAct g • H = H') (x : X) :
    _root_.MulAction.orbit H' (g • x) = g • _root_.MulAction.orbit H x := by
  ext y
  rw [Set.mem_smul_set_iff_inv_smul_mem, ← _root_.MulAction.orbitRel_apply,
    ← _root_.MulAction.orbitRel_apply, ← orbitRel_smul_smul_iff_of_conjAct_smul_eq h,
    smul_inv_smul]

open _root_.MulAction in
/-- For a normal subgroup {lean}`N`, the stabilizer of $`g \cdot a` in {lean}`N` is the conjugate by
{lean}`g` of the stabilizer of {lean}`a` in {lean}`N`. This is the form of
{name}`MulAction.stabilizer_smul_eq_stabilizer_map_conj` for the action of a normal subgroup. -/
theorem stabilizer_smul_eq_conjNormal_smul {G X : Type*} [Group G] [MulAction G X]
    {N : Subgroup G} [N.Normal] (g : G) (a : X) :
    stabilizer N (g • a) = (MulAut.conjNormal g : MulAut N) • stabilizer N a := by
  ext n
  simp [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, Subgroup.smul_def, mul_smul,
    inv_smul_eq_iff]

end TauCeti.MulAction

open _root_.MulAction in
/-- *A point stabilizer acts faithfully by conjugation on a transitive normal subgroup*: for a
faithful action and a normal subgroup {lean}`N` acting transitively, conjugation
{lean}`stabilizer G x →* MulAut N` is injective. -/
theorem Subgroup.stabilizer_conjNormal_injective {G X : Type*} [Group G] [MulAction G X]
    [FaithfulSMul G X] (N : Subgroup G) [N.Normal] [IsPretransitive N X] (x : X) :
    Function.Injective ((MulAut.conjNormal (H := N)).comp (stabilizer G x).subtype) := by
  refine (injective_iff_map_eq_one _).mpr fun h hh ↦
    Subtype.ext (eq_of_smul_eq_smul (α := X) fun y ↦ ?_)
  rw [MonoidHom.comp_apply, Subgroup.coe_subtype] at hh
  obtain ⟨n, rfl⟩ := exists_smul_eq N x y
  have hcomm : (h : G) * n = n * h :=
    (Subgroup.mem_centralizer_iff.1 ((MulAut.ker_conjNormal N).le hh) n n.property).symm
  rw [OneMemClass.coe_one, subgroup_smul_def, ← mul_smul, hcomm, mul_smul,
    mem_stabilizer_iff.mp h.property, one_smul]
