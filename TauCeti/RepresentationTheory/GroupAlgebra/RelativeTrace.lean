/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.Algebra.Subalgebra.Centralizer
public import Mathlib.GroupTheory.DoubleCoset
public import Mathlib.Algebra.Group.Subgroup.Pointwise
public import TauCeti.GroupTheory.DoubleCoset.Finite
public import TauCeti.GroupTheory.Index.Basic
public import Mathlib.GroupTheory.Sylow
public import TauCeti.RepresentationTheory.RelativeNorm
public import TauCeti.Algebra.MonoidAlgebra.Augmentation.Basic
import TauCeti.Algebra.Group.Subgroup.Pointwise
import TauCeti.Algebra.CharP.Lemmas
import TauCeti.GroupTheory.Coset.Basic
import TauCeti.GroupTheory.DoubleCoset.Cover
import scripts.DocRoles

set_option doc.verso true

/-!
# Relative traces in a group algebra

A group $`G` acts on its group algebra $`R[G]` by conjugation, $`x \mapsto g x g^{-1}`
({forward}`TauCeti.conjRepresentation`). For a subgroup $`H \le G` the fixed points $`R[G]^H` form a
subalgebra, the centralizer of the image of $`H` ({forward}`TauCeti.conjInvariants`). The centre of
$`R[G]` is contained in every $`R[G]^H`, and it is $`R[G]^G`, a commutative ring; the trivial
subgroup fixes all of $`R[G]`.

For subgroups $`Q \le P` with $`Q` of finite index in $`P`, the *relative trace*
$`\operatorname{Tr}_Q^P : R[G]^Q \to R[G]^P` sends $`a` to $`\sum_{x \in P/Q} x a x^{-1}`
({forward}`TauCeti.relTrace`). It is the relative norm {name}`Representation.relNorm` of the
conjugation representation of $`P` at $`Q`, and does not depend on the transversal
({forward}`TauCeti.relTrace_apply_eq_sum_of_bijective`). It is the identity for $`Q = P`, it
multiplies $`P`-fixed elements, and augmentations, by the index $`|P : Q|`, it is transitive along
$`S \le Q \le P`, and it is a map of $`R[G]^P`-bimodules:
$`\operatorname{Tr}_Q^P(a) b = \operatorname{Tr}_Q^P(a b)` and
$`b \operatorname{Tr}_Q^P(a) = \operatorname{Tr}_Q^P(b a)` for $`b \in R[G]^P`. Its image
$`R[G]^P_Q` is therefore a two-sided ideal of $`R[G]^P` ({forward}`TauCeti.relTraceIdeal`),
decreasing as $`Q` shrinks and equal to $`R[G]^P` for $`Q = P`. On the centralizer $`C_G(P)` the
coefficients of $`\operatorname{Tr}_Q^P(a)` are $`|P : Q|` times those of $`a`. For $`g \in G`, the
relative trace of $`g` from its stabilizer $`P \sqcap C_G(g)` is the sum of the $`P`-conjugates of
$`g`, each once.

Conjugation by $`g \in G` is an algebra isomorphism $`R[G]^H \simeq R[G]^{gHg^{-1}}`
({forward}`TauCeti.conjInvariantsEquiv`), and it carries $`\operatorname{Tr}_Q^P` to
$`\operatorname{Tr}_{gQg^{-1}}^{gPg^{-1}}`. For $`T \le P`, the *Mackey formula* expresses
$`\operatorname{Tr}_Q^P(a)`, viewed in $`R[G]^T`, as the sum over the double cosets $`TxQ` in $`P`
of the traces from $`T \cap xQx^{-1}` to $`T` of $`x a x^{-1}`.

Relative traces from subgroups of index invertible in $`R` are onto: if $`|P : H|` is a unit of
$`R`, then $`\operatorname{Tr}_H^P(|P : H|^{-1} b) = b` for $`b \in R[G]^P`, so
$`\operatorname{Tr}_H^P(R[G]^H) = R[G]^P` ({forward}`TauCeti.relTraceIdeal_eq_top_of_isUnit_index`)
and $`\operatorname{Tr}_H^L(R[G]^H) = \operatorname{Tr}_P^L(R[G]^P)` for $`P \le L`. In
characteristic $`p` this applies to a Sylow $`p`-subgroup $`S` of $`P`, so
$`\operatorname{Tr}_S^L(R[G]^S) = \operatorname{Tr}_P^L(R[G]^P)`
({forward}`TauCeti.relTraceIdeal_eq_of_subgroupOf_eq_sylow`). For $`P = G`, every element of the
centre $`R[G]^G` is a trace from $`S` ({forward}`TauCeti.relTraceIdeal_sylow_eq_top`).

For a $`p`-subgroup $`P` of a finite group in characteristic $`p`, the ideals $`R[G]^P_Q` for
$`Q < P` lie in the kernel of the Brauer homomorphism of $`P`, and the defect groups of the blocks
of $`R[G]` are described through them.

## Main definitions

* {forward}`TauCeti.conjRepresentation` applied to $`R` and $`G`: the conjugation representation of
  $`G` on $`R[G]`.
* {forward}`TauCeti.conjInvariants` applied to $`R` and $`H`: the subalgebra $`R[G]^H` of $`H`-fixed
  elements.
* {forward}`TauCeti.relTrace` applied to $`R`, $`Q` and $`P`: the relative trace
  $`\operatorname{Tr}_Q^P : R[G]^Q \to R[G]^P`.
* {forward}`TauCeti.relTraceIdeal` applied to $`R` and the inclusion hQP of $`Q \le P`: its image
  $`R[G]^P_Q`, a two-sided ideal of $`R[G]^P`.
* {forward}`TauCeti.conjInvariantsEquiv` applied to $`R`, $`g` and $`H`: conjugation by $`g` as an
  algebra isomorphism $`R[G]^H \simeq R[G]^{gHg^{-1}}`.
* {forward}`TauCeti.conjInvariantsBotEquiv` applied to $`R`: the algebra isomorphism
  $`R[G] \simeq R[G]^1`, each element as a $`1`-fixed element.

## Main results

* {forward}`TauCeti.conjInvariants_top`, {forward}`TauCeti.conjInvariants_bot`: $`R[G]^G = Z(R[G])`
  and $`R[G]^1 = R[G]`.
* {forward}`TauCeti.mem_conjInvariants_closure_iff`: $`R[G]^{\langle S\rangle}` is the centralizer
  of $`S`.
* {forward}`TauCeti.relTrace_apply_eq_sum_of_bijective`:
  $`\operatorname{Tr}_Q^P(a) = \sum_i s_i a s_i^{-1}` for every transversal.
* {forward}`TauCeti.coe_relTrace_bot_top`: $`\operatorname{Tr}_1^G(a) = \sum_{g \in G} g a g^{-1}`
  for a finite group $`G`.
* {forward}`TauCeti.relTrace_self`, {forward}`TauCeti.relTrace_apply_of_mem`:
  $`\operatorname{Tr}_P^P = id`, and $`\operatorname{Tr}_Q^P(a) = |P : Q| a` for $`a \in R[G]^P`.
* {forward}`TauCeti.relTrace_relTrace`: transitivity
  $`\operatorname{Tr}_Q^P \circ \operatorname{Tr}_S^Q = \operatorname{Tr}_S^P`.
* {forward}`TauCeti.relTrace_mul`, {forward}`TauCeti.mul_relTrace`: the product formulas.
* {forward}`TauCeti.augmentation_relTrace`:
  $`\varepsilon(\operatorname{Tr}_Q^P(a)) = |P : Q| \varepsilon(a)`.
* {forward}`TauCeti.coeff_relTrace_of_mem_centralizer`: $`\operatorname{Tr}_Q^P(a)` has coefficient
  $`|P : Q| a_c` at $`c \in C_G(P)`.
* {forward}`TauCeti.coeff_relTrace_single_inf_centralizer`: the relative trace of $`g` from its
  stabilizer in $`P` is the sum of the $`P`-conjugates of $`g`, each once.
* {forward}`TauCeti.relTraceIdeal_mono`, {forward}`TauCeti.relTraceIdeal_self`:
  $`R[G]^P_S \le R[G]^P_Q` for $`S \le Q \le P`, and $`R[G]^P_P = R[G]^P`.
* {forward}`TauCeti.conjInvariantsEquiv_relTrace`:
  $`g \operatorname{Tr}_Q^P(a) g^{-1} = \operatorname{Tr}_{gQg^{-1}}^{gPg^{-1}}(g a g^{-1})`.
* {forward}`TauCeti.mem_relTraceIdeal_conj`: a central element that is a trace from $`P` is a trace
  from every conjugate $`gPg^{-1}`.
* {forward}`TauCeti.mapDomainRingHom_subtype_relTrace_top`: for $`D \le N \le G`, pushing the trace
  $`\operatorname{Tr}_{D \cap N}^N(a)` of $`R[N]` forward to $`R[G]` gives the trace
  $`\operatorname{Tr}_D^N` computed in $`R[G]`.
* {forward}`TauCeti.inclusion_relTrace_eq_sum_relTrace_conj`,
  {forward}`TauCeti.inclusion_relTrace_eq_sum_doubleCoset`: the Mackey formula
  $`\operatorname{Tr}_Q^P(a) = \sum_{TxQ} \operatorname{Tr}_{T \cap xQx^{-1}}^T(x a x^{-1})` in
  $`R[G]^T` for $`T \le P`, over any system of double coset representatives and over the double
  coset quotient.
* {forward}`TauCeti.relTrace_inclusion_smul_of_mul_index_eq_one`: $`\operatorname{Tr}_H^P(r b) = b`
  when $`r |P : H| = 1` and $`b \in R[G]^P`.
* {forward}`TauCeti.relTraceIdeal_eq_of_subgroupOf_eq_sylow`: in characteristic $`p`,
  $`\operatorname{Tr}_S^L(R[G]^S) = \operatorname{Tr}_P^L(R[G]^P)` for a Sylow $`p`-subgroup $`S` of
  $`P \le L`.
* {forward}`TauCeti.relTraceIdeal_sylow_eq_top`: in characteristic $`p`,
  $`\operatorname{Tr}_S^G(R[G]^S) = R[G]^G` for a Sylow $`p`-subgroup $`S`.

## References

* P. Webb, _A Course in Finite Group Representation Theory_, Lemma 11.3.1, pp. 194–195, and
  Proposition 12.4.1, p. 238.
-/

public section

namespace TauCeti

open MonoidAlgebra

section Semiring

variable (R G : Type*) [CommSemiring R] [Group G]

/-- The *conjugation representation* of {lean}`G` on its group algebra $`R[G]`: $`g` acts by the
algebra automorphism $`x \mapsto g x g^{-1}`, which sends $`\operatorname{single}(h, r)` to
$`\operatorname{single}(g h g^{-1}, r)`. -/
noncomputable def conjRepresentation : Representation R G (MonoidAlgebra R G) :=
  (AlgEquiv.toLinearMapHom R (MonoidAlgebra R G)).comp
    ((MonoidAlgebra.domCongrAut (R := R) (A := R)).comp MulAut.conj)

variable {R G}

/-- The conjugation representation is the algebra automorphism {name}`MonoidAlgebra.domCongr` of the
inner automorphism of {lean}`g`. -/
theorem conjRepresentation_apply (g : G) (x : MonoidAlgebra R G) :
    conjRepresentation R G g x = MonoidAlgebra.domCongr R R (MulAut.conj g) x := by
  simp [conjRepresentation]

/-- The algebra automorphism {name}`MonoidAlgebra.domCongrAut` of the inner automorphism of
{lean}`g` is the conjugation representation of {lean}`g`. -/
theorem domCongrAut_conj_apply (g : G) (x : MonoidAlgebra R G) :
    MonoidAlgebra.domCongrAut (R := R) (A := R) (MulAut.conj g) x = conjRepresentation R G g x := by
  rw [conjRepresentation_apply, MonoidAlgebra.domCongrAut_apply]

/-- The coefficient of $`g x g^{-1}` at {lean}`h` is the coefficient of {lean}`x` at $`g^{-1} h g`.
-/
@[simp]
theorem coeff_conjRepresentation (g : G) (x : MonoidAlgebra R G) (h : G) :
    (conjRepresentation R G g x).coeff h = x.coeff (g⁻¹ * h * g) := by
  simp [conjRepresentation_apply]

/-- Conjugation by {lean}`g` sends {lean}`single h r` to $`\operatorname{single}(g h g^{-1}, r)`. -/
@[simp]
theorem conjRepresentation_single (g h : G) (r : R) :
    conjRepresentation R G g (single h r) = single (g * h * g⁻¹) r := by
  simp [conjRepresentation_apply]

/-- Conjugation by {lean}`g` fixes the identity $`1` of $`R[G]`. -/
@[simp]
theorem conjRepresentation_one (g : G) : conjRepresentation R G g 1 = 1 := by
  rw [conjRepresentation_apply, map_one]

/-- Conjugation by {lean}`g` is $`x \mapsto g x g^{-1}` in $`R[G]`. -/
theorem conjRepresentation_apply_eq_mul (g : G) (x : MonoidAlgebra R G) :
    conjRepresentation R G g x = of R G g * x * of R G g⁻¹ := by
  ext h
  simp [of_apply, coeff_single_mul_apply, coeff_mul_single_apply, mul_assoc]

/-- Summing the conjugates $`g x g^{-1}` over a finite group gives the sum of the conjugates
$`g^{-1} x g`, reindexed by $`g \mapsto g^{-1}`. -/
theorem sum_conjRepresentation_eq_sum_inv_mul_mul [Fintype G] (x : MonoidAlgebra R G) :
    ∑ g : G, conjRepresentation R G g x = ∑ g : G, of R G g⁻¹ * x * of R G g := by
  refine Fintype.sum_equiv (Equiv.inv G) _ _ fun g => ?_
  rw [conjRepresentation_apply_eq_mul, Equiv.inv_apply, inv_inv]

/-- Conjugation by {lean}`g` is multiplicative. -/
theorem conjRepresentation_mul (g : G) (x y : MonoidAlgebra R G) :
    conjRepresentation R G g (x * y) = conjRepresentation R G g x * conjRepresentation R G g y :=
  map_mul (MonoidAlgebra.domCongr R R (MulAut.conj g)) x y

/-- Conjugating by {lean}`h` and then by {lean}`g` is conjugating by $`g \cdot h`. This is not a
simp lemma: simp normalises {lean}`conjRepresentation R G (g * h)` the other way, with
{name}`map_mul`. -/
theorem conjRepresentation_conjRepresentation (g h : G) (x : MonoidAlgebra R G) :
    conjRepresentation R G g (conjRepresentation R G h x) = conjRepresentation R G (g * h) x := by
  rw [map_mul, mul_apply_eq_comp]

/-- Conjugation preserves the augmentation: $`\varepsilon(g x g^{-1}) = \varepsilon(x)`. -/
@[simp]
theorem augmentation_conjRepresentation (g : G) (x : MonoidAlgebra R G) :
    augmentation R G (conjRepresentation R G g x) = augmentation R G x := by
  simp [conjRepresentation_apply_eq_mul, of_apply]

variable (R) in
/-- The subalgebra $`R[G]^H` of elements of $`R[G]` fixed by conjugation by {lean}`H`: the
centralizer in $`R[G]` of the group elements of {lean}`H`
({forward}`TauCeti.mem_conjInvariants_iff`). -/
noncomputable def conjInvariants (H : Subgroup G) : Subalgebra R (MonoidAlgebra R G) :=
  Subalgebra.centralizer R (of R G '' H)

/-- An element lies in $`R[G]^H` when it commutes with every element of {lean}`H`. -/
theorem mem_conjInvariants_iff_commute {H : Subgroup G} {x : MonoidAlgebra R G} :
    x ∈ conjInvariants R H ↔ ∀ h ∈ H, of R G h * x = x * of R G h := by
  simp [conjInvariants, Subalgebra.mem_centralizer_iff]

/-- An element lies in $`R[G]^{\langle S\rangle}` exactly when it commutes with every element of
{lean}`S`. -/
theorem mem_conjInvariants_closure_iff {S : Set G} {x : MonoidAlgebra R G} :
    x ∈ conjInvariants R (Subgroup.closure S) ↔ ∀ g ∈ S, of R G g * x = x * of R G g := by
  rw [mem_conjInvariants_iff_commute]
  refine ⟨fun h g hg => h g (Subgroup.subset_closure hg), fun h g hg => ?_⟩
  induction hg using Subgroup.closure_induction with
  | mem g hg => exact h g hg
  | one => rw [map_one, one_mul, mul_one]
  | mul a b _ _ ha hb => rw [map_mul, mul_assoc, hb, ← mul_assoc, ha, mul_assoc]
  | inv a _ ha =>
    -- `a` is a unit of `R[G]`, so its inverse commutes with `x` as well
    have hc : Commute (((of R G).toHomUnits a : (MonoidAlgebra R G)ˣ) : MonoidAlgebra R G) x := by
      rw [MonoidHom.coe_toHomUnits]
      exact ha
    simpa only [← map_inv, MonoidHom.coe_toHomUnits] using hc.units_inv_left.eq

/-- An element lies in $`R[G]^{\langle g\rangle}` exactly when it commutes with {lean}`g`. -/
theorem mem_conjInvariants_zpowers_iff {g : G} {x : MonoidAlgebra R G} :
    x ∈ conjInvariants R (Subgroup.zpowers g) ↔ of R G g * x = x * of R G g := by
  rw [Subgroup.zpowers_eq_closure, mem_conjInvariants_closure_iff, Set.forall_mem_singleton]

/-- An element lies in $`R[G]^H` when conjugation by every element of {lean}`H` fixes it. -/
theorem mem_conjInvariants_iff {H : Subgroup G} {x : MonoidAlgebra R G} :
    x ∈ conjInvariants R H ↔ ∀ h ∈ H, conjRepresentation R G h x = x := by
  rw [mem_conjInvariants_iff_commute]
  refine forall₂_congr fun h _ => ?_
  rw [conjRepresentation_apply_eq_mul]
  constructor
  · intro hx
    rw [hx, mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]
  · intro hx
    conv_rhs => rw [← hx]
    rw [mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one]

/-- An element lies in $`R[G]^H` when its coefficients are constant on {lean}`H`-conjugates. -/
theorem mem_conjInvariants_iff_coeff {H : Subgroup G} {x : MonoidAlgebra R G} :
    x ∈ conjInvariants R H ↔ ∀ h ∈ H, ∀ g : G, x.coeff (h * g * h⁻¹) = x.coeff g := by
  rw [mem_conjInvariants_iff]
  constructor
  · intro hx h hh g
    conv_lhs => rw [← hx h hh]
    simp [mul_assoc]
  · intro hx h hh
    ext g
    simpa using hx h⁻¹ (H.inv_mem hh) g

/-- Fixed points under a larger subgroup are fixed under a smaller one. -/
theorem conjInvariants_anti {H K : Subgroup G} (hHK : H ≤ K) :
    conjInvariants R K ≤ conjInvariants R H :=
  Subalgebra.centralizer_le R _ _ (Set.image_mono hHK)

/-- The centre of $`R[G]` is fixed by every subgroup. -/
theorem center_le_conjInvariants (H : Subgroup G) :
    Subalgebra.center R (MonoidAlgebra R G) ≤ conjInvariants R H :=
  Subalgebra.center_le_centralizer R _

/-- The fixed points of conjugation by all of {lean}`G` are the centre of $`R[G]`. -/
theorem conjInvariants_top :
    conjInvariants R (⊤ : Subgroup G) = Subalgebra.center R (MonoidAlgebra R G) := by
  refine le_antisymm (fun x hx => Subalgebra.mem_center_iff.2 fun y => ?_)
    (center_le_conjInvariants ⊤)
  rw [mem_conjInvariants_iff_commute] at hx
  induction y using MonoidAlgebra.induction_on with
  | of g => exact hx g (Subgroup.mem_top g)
  | add y z hy hz => rw [add_mul, mul_add, hy, hz]
  | smul r y hy => rw [smul_mul_assoc, mul_smul_comm, hy]

/-- The centre $`R[G]^G` is a commutative semiring. -/
noncomputable instance instCommSemiringConjInvariantsTop :
    CommSemiring (conjInvariants R (⊤ : Subgroup G)) :=
  { (inferInstance : Semiring (conjInvariants R (⊤ : Subgroup G))) with
    mul_comm x y := Subtype.ext <| by
      have hy : (y : MonoidAlgebra R G) ∈ Subalgebra.center R (MonoidAlgebra R G) := by
        rw [← conjInvariants_top]; exact y.property
      exact Subalgebra.mem_center_iff.1 hy x }

/-- The trivial subgroup fixes all of $`R[G]`. -/
@[simp]
theorem conjInvariants_bot : conjInvariants R (⊥ : Subgroup G) = ⊤ :=
  eq_top_iff.2 fun x _ => mem_conjInvariants_iff.2 fun h hh => by
    rw [Subgroup.mem_bot.1 hh, map_one, one_apply_eq_self]

variable (R) in
/-- $`R[G]` as the subalgebra $`R[G]^1` of elements fixed by the trivial subgroup. -/
noncomputable def conjInvariantsBotEquiv :
    MonoidAlgebra R G ≃ₐ[R] conjInvariants R (⊥ : Subgroup G) :=
  Subalgebra.topEquiv.symm.trans (Subalgebra.equivOfEq _ _ conjInvariants_bot.symm)

/-- The isomorphism $`R[G] \simeq R[G]^1` is the identity on underlying elements. -/
@[simp]
theorem coe_conjInvariantsBotEquiv (x : MonoidAlgebra R G) :
    (conjInvariantsBotEquiv R x : MonoidAlgebra R G) = x := by
  simp [conjInvariantsBotEquiv]

/-- The inverse of $`R[G] \simeq R[G]^1` forgets that an element is $`1`-fixed. -/
@[simp]
theorem conjInvariantsBotEquiv_symm_apply (y : conjInvariants R (⊥ : Subgroup G)) :
    (conjInvariantsBotEquiv R).symm y = (y : MonoidAlgebra R G) := by
  obtain ⟨x, rfl⟩ := (conjInvariantsBotEquiv R).surjective y
  simp

end Semiring

section Ring

variable {R : Type*} [CommRing R]

/-- The subalgebra $`R[G]^H` is the module of invariants of the conjugation representation
restricted to {lean}`H`. -/
theorem conjInvariants_toSubmodule {G : Type*} [Group G] (H : Subgroup G) :
    Subalgebra.toSubmodule (conjInvariants R H) =
      Representation.invariants ((conjRepresentation R G).comp H.subtype) := by
  ext x
  rw [Subalgebra.mem_toSubmodule, mem_conjInvariants_iff, Representation.mem_invariants]
  exact ⟨fun hx h => hx h h.property, fun hx h hh => hx ⟨h, hh⟩⟩

/-- The centre $`R[G]^G` is a commutative ring. -/
noncomputable instance instCommRingConjInvariantsTop {G : Type*} [Group G] :
    CommRing (conjInvariants R (⊤ : Subgroup G)) :=
  { (inferInstance : CommSemiring (conjInvariants R (⊤ : Subgroup G))),
    (inferInstance : Ring (conjInvariants R (⊤ : Subgroup G))) with }

end Ring

section RelTrace

variable (R : Type*) [CommSemiring R] {G : Type*} [Group G] {S Q P : Subgroup G}

attribute [local instance] Subgroup.fintypeQuotientOfFiniteIndex

/-- The *relative trace* $`\operatorname{Tr}_Q^P : R[G]^Q \to R[G]^P` for subgroups {lean}`Q` and
{lean}`P` with $`Q \sqcap P` of finite index in {lean}`P`:
$`a \mapsto \sum_{x \in P/(Q \sqcap P)} x a x^{-1}`, summed over any transversal of $`Q \sqcap P` in
{lean}`P` ({forward}`TauCeti.relTrace_apply_eq_sum_of_bijective`). It is the relative norm
{name}`Representation.relNorm` of the conjugation representation of {lean}`P` at
{lean}`Q.subgroupOf P`. The case of interest is $`Q \le P`, which the API lemmas assume where they
need it. -/
noncomputable def relTrace (Q P : Subgroup G) [(Q.subgroupOf P).FiniteIndex] :
    conjInvariants R Q →ₗ[R] conjInvariants R P where
  toFun a :=
    ⟨Representation.relNorm ((conjRepresentation R G).comp P.subtype) (Q.subgroupOf P) a,
      mem_conjInvariants_iff.2 fun g hg =>
        Representation.relNorm_apply_eq_self ((conjRepresentation R G).comp P.subtype)
          (H := Q.subgroupOf P) (fun h => mem_conjInvariants_iff.1 a.property _
            (Subgroup.mem_subgroupOf.1 h.property)) ⟨g, hg⟩⟩
  map_add' a b := Subtype.ext (map_add _ (a : MonoidAlgebra R G) b)
  map_smul' c a := Subtype.ext (map_smul _ c (a : MonoidAlgebra R G))

variable {R} [(Q.subgroupOf P).FiniteIndex]

/-- The relative trace sums the conjugates of {lean}`a` over the chosen representatives of $`P/Q`.
-/
theorem coe_relTrace (a : conjInvariants R Q) :
    (relTrace R Q P a : MonoidAlgebra R G) =
      ∑ q : P ⧸ Q.subgroupOf P, conjRepresentation R G (q.out : G) a :=
  Representation.relNorm_apply _

/-- The relative trace multiplies the augmentation by the index:
$`\varepsilon(\operatorname{Tr}_Q^P(a)) = |P : Q| \varepsilon(a)`. -/
@[simp]
theorem augmentation_relTrace (a : conjInvariants R Q) :
    augmentation R G (relTrace R Q P a : MonoidAlgebra R G) =
      (Q.subgroupOf P).index • augmentation R G (a : MonoidAlgebra R G) := by
  rw [coe_relTrace, map_sum]
  simp only [augmentation_conjRepresentation, Finset.sum_const, Finset.card_univ,
    Subgroup.index, Nat.card_eq_fintype_card]

/-- *The relative trace does not depend on the transversal.* For any family $`s : \iota \to P` whose
cosets enumerate $`P/Q` bijectively, $`\operatorname{Tr}_Q^P(a) = \sum_i s_i a s_i^{-1}`. -/
theorem relTrace_apply_eq_sum_of_bijective {ι : Type*} [Fintype ι] (s : ι → P)
    (hs : Function.Bijective fun i => (s i : P ⧸ Q.subgroupOf P)) (a : conjInvariants R Q) :
    (relTrace R Q P a : MonoidAlgebra R G) = ∑ i, conjRepresentation R G (s i : G) a :=
  Representation.relNorm_apply_eq_sum_of_bijective _ s hs fun h =>
    mem_conjInvariants_iff.1 a.property _ (Subgroup.mem_subgroupOf.1 h.property)

/-- The relative trace from the trivial subgroup to the whole of a finite group {lean}`G` is the sum
of all conjugates: $`\operatorname{Tr}_1^G(a) = \sum_{g \in G} g a g^{-1}`. -/
theorem coe_relTrace_bot_top [Fintype G] (a : conjInvariants R (⊥ : Subgroup G)) :
    (relTrace R ⊥ ⊤ a : MonoidAlgebra R G) = ∑ g : G, conjRepresentation R G g a := by
  refine relTrace_apply_eq_sum_of_bijective (fun g => ⟨g, Subgroup.mem_top g⟩)
    ⟨fun g h hgh => ?_, fun q => ?_⟩ a
  · have := QuotientGroup.leftRel_apply.1 (Quotient.exact hgh)
    rw [Subgroup.mem_subgroupOf, Subgroup.mem_bot] at this
    simpa [inv_mul_eq_one] using this
  · induction q using QuotientGroup.induction_on with
    | H x => exact ⟨x, rfl⟩

/-- On {lean}`P`-fixed elements, the relative trace is multiplication by the index $`|P : Q|`. -/
theorem relTrace_apply_of_mem {a : conjInvariants R Q} (ha : (a : MonoidAlgebra R G) ∈
    conjInvariants R P) : (relTrace R Q P a : MonoidAlgebra R G) = (Q.subgroupOf P).index • a :=
  Representation.relNorm_apply_of_forall_apply_eq _ fun g =>
    mem_conjInvariants_iff.1 ha _ g.property

/-- *The trace from the trivial subgroup.* For finite {lean}`P`,
$`\operatorname{Tr}_1^P(a) = \sum_{g \in P} g a g^{-1}`. -/
theorem relTrace_bot_apply [Fintype P] (a : conjInvariants R (⊥ : Subgroup G)) :
    (relTrace R ⊥ P a : MonoidAlgebra R G) = ∑ g : P, conjRepresentation R G (g : G) a := by
  refine relTrace_apply_eq_sum_of_bijective id ⟨fun g h hgh => ?_, QuotientGroup.mk_surjective⟩ a
  rwa [QuotientGroup.eq, Subgroup.bot_subgroupOf, Subgroup.mem_bot, inv_mul_eq_one] at hgh

/-- The coefficient of $`\operatorname{Tr}_Q^P(a)` at {lean}`c` is
$`\sum_{xQ \in P/Q} a(x^{-1} c x)`, the summand evaluated at the chosen representatives. -/
theorem coeff_relTrace (a : conjInvariants R Q) (c : G) :
    (relTrace R Q P a : MonoidAlgebra R G).coeff c =
      ∑ q : P ⧸ Q.subgroupOf P, (a : MonoidAlgebra R G).coeff ((q.out : G)⁻¹ * c * q.out) := by
  rw [coe_relTrace, coeff_sum]
  simp only [sum_apply, coeff_conjRepresentation]

/-- The coefficient of $`\operatorname{Tr}_Q^P(a)` at an element of $`C_G(P)` is $`|P : Q|` times
that of {lean}`a`. -/
theorem coeff_relTrace_of_mem_centralizer (a : conjInvariants R Q) {c : G}
    (hc : c ∈ Subgroup.centralizer (P : Set G)) :
    (relTrace R Q P a : MonoidAlgebra R G).coeff c =
      (Q.subgroupOf P).index • (a : MonoidAlgebra R G).coeff c := by
  classical
  rw [coeff_relTrace]
  have hconj (q : P) : (q : G)⁻¹ * c * q = c :=
    Commute.inv_mul_cancel (Subgroup.mem_centralizer_iff.1 hc q q.property)
  simp only [hconj, Finset.sum_const, Finset.card_univ, Subgroup.index_eq_card,
    Fintype.card_eq_nat_card]

/-- The coefficient of $`x a x^{-1}` at {lean}`c`, for $`a \in R[G]^Q`, only depends on the coset
$`xQ`. -/
theorem coeff_inv_mul_mul_eq_of_inv_mul_mem (a : conjInvariants R Q) (c : G) {x y : G}
    (hxy : x⁻¹ * y ∈ Q) :
    (a : MonoidAlgebra R G).coeff (x⁻¹ * c * x) = (a : MonoidAlgebra R G).coeff (y⁻¹ * c * y) := by
  rw [← mem_conjInvariants_iff_coeff.1 a.property _ (Q.inv_mem hxy) (x⁻¹ * c * x)]
  congr 1
  group

variable (hQP : Q ≤ P)

/-- On $`R[G]^P`, viewed inside $`R[G]^Q`, the relative trace is multiplication by $`|P : Q|`. -/
theorem relTrace_inclusion (b : conjInvariants R P) :
    relTrace R Q P (Subalgebra.inclusion (conjInvariants_anti hQP) b) =
      (Q.subgroupOf P).index • b :=
  Subtype.ext (relTrace_apply_of_mem (a := Subalgebra.inclusion _ b) b.property)

/-- $`\operatorname{Tr}_P^P` is the identity of $`R[G]^P`. -/
@[simp]
theorem relTrace_self [(P.subgroupOf P).FiniteIndex] (a : conjInvariants R P) :
    relTrace R P P a = a := by
  ext1
  rw [relTrace_apply_of_mem a.property, Subgroup.subgroupOf_self, Subgroup.index_top,
    one_smul]

/-- *Transitivity of relative traces.* For $`S \le Q \le P`,
$`\operatorname{Tr}_Q^P \circ \operatorname{Tr}_S^Q = \operatorname{Tr}_S^P`. -/
theorem relTrace_relTrace (hSQ : S ≤ Q) (hQP : Q ≤ P) [(S.subgroupOf Q).FiniteIndex]
    [(S.subgroupOf P).FiniteIndex] (a : conjInvariants R S) :
    relTrace R Q P (relTrace R S Q a) = relTrace R S P a := by
  -- Cosets of `S` in `Q`, read inside `P`, enumerate `Q/S` through `Q.subgroupOf P ≃* Q`.
  have hE := Subgroup.mk_mulEquiv_out_bijective (Subgroup.subgroupOfEquivOfLe hQP)
    (H := (S.subgroupOf P).subgroupOf (Q.subgroupOf P)) (H' := S.subgroupOf Q)
    fun _ => by simp [Subgroup.mem_subgroupOf]
  have := Finite.of_injective _ hE.1
  have := Fintype.ofFinite (Q.subgroupOf P ⧸ (S.subgroupOf P).subgroupOf (Q.subgroupOf P))
  ext1
  rw [relTrace_apply_eq_sum_of_bijective _
      (Subgroup.mk_out_mul_out_bijective (Subgroup.subgroupOf_mono P hSQ)),
    Fintype.sum_prod_type, coe_relTrace]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [relTrace_apply_eq_sum_of_bijective _ hE, map_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Subgroup.coe_mul, map_mul, mul_apply_eq_comp]
  simp [Subgroup.subgroupOfEquivOfLe_apply_coe]

/-- *Product formula.* For $`a \in R[G]^Q` and $`b \in R[G]^P`,
$`\operatorname{Tr}_Q^P(a) b = \operatorname{Tr}_Q^P(a b)`. -/
theorem relTrace_mul (a : conjInvariants R Q) (b : conjInvariants R P) :
    relTrace R Q P a * b =
      relTrace R Q P (a * Subalgebra.inclusion (conjInvariants_anti hQP) b) := by
  ext1
  rw [Subalgebra.coe_mul, coe_relTrace, coe_relTrace, Finset.sum_mul]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Subalgebra.coe_mul, Subalgebra.coe_inclusion, conjRepresentation_mul,
    mem_conjInvariants_iff.1 b.property _ q.out.property]

/-- *Product formula.* For $`a \in R[G]^Q` and $`b \in R[G]^P`,
$`b \operatorname{Tr}_Q^P(a) = \operatorname{Tr}_Q^P(b a)`. -/
theorem mul_relTrace (a : conjInvariants R Q) (b : conjInvariants R P) :
    b * relTrace R Q P a =
      relTrace R Q P (Subalgebra.inclusion (conjInvariants_anti hQP) b * a) := by
  ext1
  rw [Subalgebra.coe_mul, coe_relTrace, coe_relTrace, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Subalgebra.coe_mul, Subalgebra.coe_inclusion, conjRepresentation_mul,
    mem_conjInvariants_iff.1 b.property _ q.out.property]

variable (R) in
/-- The ideal $`R[G]^P_Q = \operatorname{Tr}_Q^P(R[G]^Q)` of $`R[G]^P`: the image of the relative
trace, an ideal by the product formula {name}`TauCeti.mul_relTrace`, and two-sided by
{name}`TauCeti.relTrace_mul`. -/
noncomputable def relTraceIdeal : Ideal (conjInvariants R P) where
  carrier := Set.range (relTrace R Q P)
  add_mem' := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨a + b, map_add _ a b⟩
  zero_mem' := ⟨0, map_zero _⟩
  smul_mem' := by
    rintro c _ ⟨a, rfl⟩
    exact ⟨_, (mul_relTrace hQP a c).symm⟩

/-- The elements of $`R[G]^P_Q` are the relative traces of elements of $`R[G]^Q`. -/
theorem mem_relTraceIdeal_iff {x : conjInvariants R P} :
    x ∈ relTraceIdeal R hQP ↔ ∃ a, relTrace R Q P a = x :=
  Iff.rfl

/-- Every relative trace $`\operatorname{Tr}_Q^P(a)` lies in $`R[G]^P_Q`. -/
@[simp]
theorem relTrace_mem_relTraceIdeal (a : conjInvariants R Q) :
    relTrace R Q P a ∈ relTraceIdeal R hQP :=
  ⟨a, rfl⟩

/-- $`R[G]^P_Q` is a two-sided ideal of $`R[G]^P`, by the product formula
{name}`TauCeti.relTrace_mul`. -/
instance instIsTwoSidedRelTraceIdeal : (relTraceIdeal R hQP).IsTwoSided where
  mul_mem_of_left b := by
    rintro ⟨a, rfl⟩
    exact ⟨_, (relTrace_mul hQP a b).symm⟩

/-- $`R[G]^P_P` is all of $`R[G]^P`, since $`\operatorname{Tr}_P^P` is the identity. -/
@[simp]
theorem relTraceIdeal_self [(P.subgroupOf P).FiniteIndex] :
    relTraceIdeal R (le_refl P) = ⊤ :=
  eq_top_iff.2 fun x _ => ⟨x, relTrace_self x⟩

/-- For $`S \le Q \le P`, $`R[G]^P_S \le R[G]^P_Q`, since
$`\operatorname{Tr}_S^P = \operatorname{Tr}_Q^P \circ \operatorname{Tr}_S^Q`. -/
theorem relTraceIdeal_mono (hSQ : S ≤ Q) [(S.subgroupOf Q).FiniteIndex]
    [(S.subgroupOf P).FiniteIndex] :
    relTraceIdeal R (hSQ.trans hQP) ≤ relTraceIdeal R hQP := by
  rintro _ ⟨a, rfl⟩
  exact ⟨relTrace R S Q a, relTrace_relTrace hSQ hQP a⟩

/-- $`R[G]^P_Q` depends on {lean}`Q` only through its value: for $`Q = Q'`,
$`R[G]^P_Q = R[G]^P_{Q'}`. -/
theorem relTraceIdeal_congr {Q' : Subgroup G} (h : Q = Q') (hQ'P : Q' ≤ P)
    [(Q'.subgroupOf P).FiniteIndex] :
    relTraceIdeal R hQP = relTraceIdeal R hQ'P := by
  subst h
  rfl

end RelTrace

section Conj

open scoped Pointwise

variable {R : Type*} [CommSemiring R] {G : Type*} [Group G]

/-- Conjugation by {lean}`g` carries $`R[G]^H` into $`R[G]^{gHg^{-1}}`. -/
theorem conjRepresentation_mem_conjInvariants (g : G) {H : Subgroup G} {x : MonoidAlgebra R G}
    (hx : x ∈ conjInvariants R H) :
    conjRepresentation R G g x ∈ conjInvariants R (MulAut.conj g • H) := by
  rw [mem_conjInvariants_iff] at hx ⊢
  intro h hh
  have := hx _ ((mem_conj_smul g H h).1 hh)
  rw [conjRepresentation_conjRepresentation, show h * g = g * (g⁻¹ * h * g) by group,
    ← conjRepresentation_conjRepresentation, this]

/-- Conjugation by {lean}`g` maps $`R[G]^H` onto $`R[G]^{gHg^{-1}}`. -/
theorem map_conjInvariants (g : G) (H : Subgroup G) :
    (conjInvariants R H).map (MonoidAlgebra.domCongrAut (R := R) (A := R) (MulAut.conj g) :
      MonoidAlgebra R G →ₐ[R] MonoidAlgebra R G) = conjInvariants R (MulAut.conj g • H) := by
  refine le_antisymm ?_ fun y hy => ⟨conjRepresentation R G g⁻¹ y, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact conjRepresentation_mem_conjInvariants g hx
  · simpa [map_inv, inv_smul_smul] using conjRepresentation_mem_conjInvariants g⁻¹ hy
  · -- the `AlgHom` coercion of an `AlgEquiv` applies as the `AlgEquiv` (`AlgEquiv.coe_toAlgHom`)
    exact (domCongrAut_conj_apply g _).trans (Representation.self_inv_apply _ g y)

variable (R) in
/-- Conjugation by {lean}`g` as an algebra isomorphism $`R[G]^H \simeq R[G]^{gHg^{-1}}`,
$`x \mapsto g x g^{-1}`. -/
noncomputable def conjInvariantsEquiv (g : G) (H : Subgroup G) :
    conjInvariants R H ≃ₐ[R] conjInvariants R (MulAut.conj g • H) :=
  ((MonoidAlgebra.domCongrAut (MulAut.conj g)).subalgebraMap _).trans
    (Subalgebra.equivOfEq _ _ (map_conjInvariants g H))

/-- The isomorphism $`R[G]^H \simeq R[G]^{gHg^{-1}}` is conjugation by {lean}`g`. -/
@[simp]
theorem coe_conjInvariantsEquiv (g : G) (H : Subgroup G) (x : conjInvariants R H) :
    (conjInvariantsEquiv R g H x : MonoidAlgebra R G) = conjRepresentation R G g x := by
  rw [conjInvariantsEquiv, AlgEquiv.trans_apply, Subalgebra.equivOfEq_apply,
    AlgEquiv.subalgebraMap_apply_coe, domCongrAut_conj_apply]

/-- The inverse of $`R[G]^H \simeq R[G]^{gHg^{-1}}` is conjugation by $`g^{-1}`. -/
@[simp]
theorem coe_conjInvariantsEquiv_symm (g : G) (H : Subgroup G)
    (y : conjInvariants R (MulAut.conj g • H)) :
    ((conjInvariantsEquiv R g H).symm y : MonoidAlgebra R G) = conjRepresentation R G g⁻¹ y := by
  obtain ⟨x, rfl⟩ := (conjInvariantsEquiv R g H).surjective y
  rw [AlgEquiv.symm_apply_apply, coe_conjInvariantsEquiv, Representation.inv_self_apply]

attribute [local instance] Subgroup.fintypeQuotientOfFiniteIndex Fintype.ofFinite

/-- *Conjugation of relative traces.*
$`g \operatorname{Tr}_Q^P(a) g^{-1} = \operatorname{Tr}_{gQg^{-1}}^{gPg^{-1}}(g a g^{-1})` (Webb,
Lemma 11.3.1, p. 194). -/
theorem conjInvariantsEquiv_relTrace (g : G) {Q P : Subgroup G} [(Q.subgroupOf P).FiniteIndex]
    (a : conjInvariants R Q) :
    conjInvariantsEquiv R g P (relTrace R Q P a) =
      relTrace R (MulAut.conj g • Q) (MulAut.conj g • P) (conjInvariantsEquiv R g Q a) := by
  let e : P ≃* (MulAut.conj g • P : Subgroup G) := Subgroup.equivSMul (MulAut.conj g) P
  have he : ∀ x : P, e x ∈ (MulAut.conj g • Q).subgroupOf (MulAut.conj g • P) ↔
      x ∈ Q.subgroupOf P := fun x => by
    simp [e, Subgroup.mem_subgroupOf, mul_assoc]
  ext1
  rw [coe_conjInvariantsEquiv, coe_relTrace, map_sum,
    relTrace_apply_eq_sum_of_bijective _ (Subgroup.mk_mulEquiv_out_bijective e he)]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [coe_conjInvariantsEquiv, conjRepresentation_conjRepresentation,
    conjRepresentation_conjRepresentation]
  congr 2
  simp [e, MulAut.smul_def, MulAut.conj_apply]

/-- The relative trace into {lean}`P` depends on {lean}`P` only through its value: for $`P = P'`,
$`\operatorname{Tr}_Q^P` and $`\operatorname{Tr}_Q^{P'}` agree in $`R[G]`. -/
theorem coe_relTrace_of_eq {Q P P' : Subgroup G} (h : P = P') [(Q.subgroupOf P).FiniteIndex]
    [(Q.subgroupOf P').FiniteIndex] (a : conjInvariants R Q) :
    (relTrace R Q P a : MonoidAlgebra R G) = relTrace R Q P' a := by
  subst h
  rfl

/-- *Traces from conjugate subgroups.* A central element that is a trace from {lean}`P` is a trace
from every conjugate $`gPg^{-1}`, since
$`g \operatorname{Tr}_P^G(a) g^{-1} = \operatorname{Tr}_{gPg^{-1}}^G(g a g^{-1})`. Applied to
$`g^{-1}`, this gives the converse. -/
theorem mem_relTraceIdeal_conj [Finite G] {P : Subgroup G}
    {x : conjInvariants R (⊤ : Subgroup G)} (hx : x ∈ relTraceIdeal R (le_top : P ≤ ⊤)) (g : G) :
    x ∈ relTraceIdeal R (le_top : MulAut.conj g • P ≤ ⊤) := by
  obtain ⟨a, rfl⟩ := (mem_relTraceIdeal_iff _).1 hx
  refine (mem_relTraceIdeal_iff _).2 ⟨conjInvariantsEquiv R g P a, Subtype.ext ?_⟩
  have h := congrArg Subtype.val (conjInvariantsEquiv_relTrace (R := R) g (P := ⊤) a)
  rw [coe_conjInvariantsEquiv,
    mem_conjInvariants_iff.1 (relTrace R P ⊤ a).property g (Subgroup.mem_top g)] at h
  rw [h, coe_relTrace_of_eq (Subgroup.conj_smul_eq_self_of_mem (Subgroup.mem_top g))]

/-- *The Mackey formula for relative traces.* For $`T \le P`, any subgroup {lean}`Q` with
$`Q \cap P` of finite index in {lean}`P`, and elements $`x_i \in P` representing each double coset
$`T x Q` in {lean}`P` exactly once,
$`\operatorname{Tr}_Q^P(a) = \sum_i \operatorname{Tr}_{T \cap x_iQx_i^{-1}}^T(x_i a x_i^{-1})` in
$`R[G]^T` (Webb, Lemma 11.3.1, p. 194). Here $`\operatorname{Tr}_{xQx^{-1}}^T` is the relative trace
from $`T \cap xQx^{-1}`, applied to the $`xQx^{-1}`-fixed element $`x a x^{-1}`; $`T \cap xQx^{-1}`
has finite index in {lean}`T` by {name}`Subgroup.finiteIndex_conj_smul_subgroupOf`. -/
theorem inclusion_relTrace_eq_sum_relTrace_conj {T Q P : Subgroup G}
    [(Q.subgroupOf P).FiniteIndex] (hTP : T ≤ P) {ι : Type*} [Fintype ι] (x : ι → P)
    (hx : ∀ y ∈ P, ∃! i, y ∈ DoubleCoset.doubleCoset (x i : G) T Q) (a : conjInvariants R Q) :
    Subalgebra.inclusion (conjInvariants_anti hTP) (relTrace R Q P a) =
      ∑ i, haveI := Subgroup.finiteIndex_conj_smul_subgroupOf Q hTP (x i).property
        relTrace R (MulAut.conj (x i : G) • Q) T (conjInvariantsEquiv R (x i : G) Q a) := by
  have := fun i => Subgroup.finiteIndex_conj_smul_subgroupOf Q hTP (x i).property
  ext1
  rw [Subalgebra.coe_inclusion, relTrace_apply_eq_sum_of_bijective _
    (Subgroup.bijective_sigma_quotient_mul_of_existsUnique_doubleCoset hTP x hx),
    Fintype.sum_sigma]
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coe_relTrace]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [coe_conjInvariantsEquiv, conjRepresentation_conjRepresentation]

/-- *The Mackey formula over the double cosets.* For $`T \le P` and any subgroup {lean}`Q` with
$`Q \cap P` of finite index in {lean}`P`,
$`\operatorname{Tr}_Q^P(a) = \sum_{TxQ \subseteq P} \operatorname{Tr}_{T \cap xQx^{-1}}^T(x a x^{-1})`
in $`R[G]^T`, summed over the double cosets $`T \backslash P / Q`, finite by
{name}`TauCeti.finite_doubleCosetQuotient`, with their chosen representatives $`x` (Webb, Lemma
11.3.1, p. 194). -/
theorem inclusion_relTrace_eq_sum_doubleCoset {T Q P : Subgroup G} [(Q.subgroupOf P).FiniteIndex]
    (hTP : T ≤ P) (a : conjInvariants R Q) :
    Subalgebra.inclusion (conjInvariants_anti hTP) (relTrace R Q P a) =
      ∑ q : DoubleCoset.Quotient (T.subgroupOf P : Set P) (Q.subgroupOf P),
        haveI := Subgroup.finiteIndex_conj_smul_subgroupOf Q hTP q.out.property
        relTrace R (MulAut.conj (q.out : G) • Q) T (conjInvariantsEquiv R (q.out : G) Q a) :=
  inclusion_relTrace_eq_sum_relTrace_conj (ι := DoubleCoset.Quotient (T.subgroupOf P : Set P)
    (Q.subgroupOf P)) hTP (fun q => Quotient.out q)
    (fun _ hy => Subgroup.existsUnique_mem_doubleCoset_out hTP hy) a

end Conj

section MapDomain

variable {R : Type*} [CommSemiring R] {H G : Type*} [Group H] [Group G]

/-- Pushing forward along a group homomorphism {lean}`f : H →* G` intertwines conjugation by
$`h \in H` with conjugation by {lean}`f h`. -/
theorem mapDomainRingHom_conjRepresentation (f : H →* G) (h : H) (x : MonoidAlgebra R H) :
    mapDomainRingHom R f (conjRepresentation R H h x) =
      conjRepresentation R G (f h) (mapDomainRingHom R f x) := by
  rw [conjRepresentation_apply_eq_mul, conjRepresentation_apply_eq_mul, map_mul, map_mul]
  simp

variable {N : Subgroup G}

/-- Pushing forward along $`N \le G` carries $`R[N]^{D \cap N}` into $`R[G]^D` for $`D \le N`. -/
theorem mapDomainRingHom_subtype_mem_conjInvariants {D : Subgroup G} (hDN : D ≤ N)
    {x : MonoidAlgebra R N} (hx : x ∈ conjInvariants R (D.subgroupOf N)) :
    mapDomainRingHom R N.subtype x ∈ conjInvariants R D := by
  rw [mem_conjInvariants_iff] at hx ⊢
  intro g hg
  have := mapDomainRingHom_conjRepresentation (R := R) N.subtype ⟨g, hDN hg⟩ x
  rw [hx _ (Subgroup.mem_subgroupOf.2 hg)] at this
  exact this.symm

/-- *Pushing a trace forward along $`N \le G`.* For $`D \le N`, the image in $`R[G]` of the trace
$`\operatorname{Tr}_{D \cap N}^N(a)` computed in $`R[N]` is the trace $`\operatorname{Tr}_D^N` of
the image of {lean}`a`, computed in $`R[G]`. -/
theorem mapDomainRingHom_subtype_relTrace_top [Finite N] {D : Subgroup G} (hDN : D ≤ N)
    (a : conjInvariants R (D.subgroupOf N)) :
    mapDomainRingHom R N.subtype (relTrace R (D.subgroupOf N) ⊤ a : MonoidAlgebra R N) =
      (relTrace R D N ⟨mapDomainRingHom R N.subtype a,
        mapDomainRingHom_subtype_mem_conjInvariants hDN a.property⟩ : MonoidAlgebra R G) := by
  classical
  have := Fintype.ofFinite (N ⧸ D.subgroupOf N)
  rw [relTrace_apply_eq_sum_of_bijective (fun q : N ⧸ D.subgroupOf N ↦ q.out)
      ⟨fun q r h ↦ by simpa using h, fun q ↦ ⟨q, by simp⟩⟩,
    relTrace_apply_eq_sum_of_bijective
      (fun q : N ⧸ D.subgroupOf N ↦ (⟨q.out, Subgroup.mem_top _⟩ : (⊤ : Subgroup N))) ?_, map_sum]
  · exact Finset.sum_congr rfl fun q _ ↦
      mapDomainRingHom_conjRepresentation N.subtype q.out (a : MonoidAlgebra R N)
  refine ⟨fun q r h ↦ ?_, fun x ↦ ?_⟩
  · rw [← q.out_eq', ← r.out_eq', QuotientGroup.eq]
    simpa [QuotientGroup.eq, Subgroup.mem_subgroupOf] using h
  · induction x using QuotientGroup.induction_on with
    | H y =>
      refine ⟨QuotientGroup.mk (y : N), ?_⟩
      rw [QuotientGroup.eq, Subgroup.mem_subgroupOf]
      exact QuotientGroup.eq.1 (QuotientGroup.out_eq' (QuotientGroup.mk (s := D.subgroupOf N)
        (y : N)))

end MapDomain

section OrbitSum

variable {R G : Type*} [CommSemiring R] [Group G]

/-- {lean}`g` is fixed by conjugation by its stabilizer. -/
theorem single_mem_conjInvariants_inf_centralizer (P : Subgroup G) (g : G) (r : R) :
    single g r ∈ conjInvariants R (P ⊓ Subgroup.centralizer {g}) := by
  rw [mem_conjInvariants_iff]
  intro h hh
  rw [conjRepresentation_single, (Subgroup.mem_centralizer_singleton_iff.1 hh.2).eq,
    mul_inv_cancel_right]

open scoped Classical in
/-- *Orbit sums are relative traces.* The relative trace of {lean}`g` from its stabilizer
$`P \sqcap C_G(g)` to {lean}`P` has coefficient {lean}`r` on each {lean}`P`-conjugate of {lean}`g`,
and $`0` elsewhere. -/
theorem coeff_relTrace_single_inf_centralizer [Finite G] (P : Subgroup G) (g : G) (r : R)
    (h : G) :
    (relTrace R (P ⊓ Subgroup.centralizer {g}) P
        ⟨single g r, single_mem_conjInvariants_inf_centralizer P g r⟩ : MonoidAlgebra R G).coeff h =
      if ∃ q ∈ P, q * g * q⁻¹ = h then r else 0 := by
  classical
  -- `P` acts on `G` by conjugation through its image `K` in `ConjAct G`.
  let K := P.map (ConjAct.toConjAct (G := G)).toMonoidHom
  let φ : P ≃* K := P.equivMapOfInjective _ ConjAct.toConjAct.injective
  have hsmul (q : P) (a : G) : φ q • a = q * a * (q : G)⁻¹ := ConjAct.toConjAct_smul _ _
  have hrel (a b : P) : QuotientGroup.leftRel ((P ⊓ Subgroup.centralizer {g}).subgroupOf P) a b ↔
      QuotientGroup.leftRel (MulAction.stabilizer K g) (φ a) (φ b) := by
    rw [QuotientGroup.leftRel_apply, QuotientGroup.leftRel_apply, ← map_inv φ, ← map_mul φ,
      MulAction.mem_stabilizer_iff, hsmul]
    simp only [Subgroup.mem_subgroupOf, Subgroup.mem_inf, SetLike.coe_mem, true_and,
      Subgroup.mem_centralizer_singleton_iff, commute_iff_eq, mul_inv_eq_iff_eq_mul]
  have := Fintype.ofFinite (MulAction.orbit K g)
  let e : MulAction.orbit K g ≃ P ⧸ (P ⊓ Subgroup.centralizer {g}).subgroupOf P :=
    ((Quotient.congr φ.toEquiv hrel).trans (MulAction.orbitEquivQuotientStabilizer K g).symm).symm
  have hs (x : MulAction.orbit K g) : ((e x).out : G) * g * ((e x).out : G)⁻¹ = x := by
    have he (q : P) : (e.symm q : G) = φ q • g := by
      simp only [e, Equiv.symm_symm, Equiv.trans_apply]
      -- `Quotient.congr` sends the class of `q` to the class of `φ q` (`Quotient.congr_mk`).
      exact MulAction.orbitEquivQuotientStabilizer_symm_apply (G := K) g (φ q)
    rw [← hsmul, ← he, QuotientGroup.out_eq', e.symm_apply_apply]
  have hbij : Function.Bijective
      fun x => ((e x).out : P ⧸ (P ⊓ Subgroup.centralizer {g}).subgroupOf P) := by
    simpa only [QuotientGroup.out_eq'] using e.bijective
  have horbit : h ∈ MulAction.orbit K g ↔ ∃ q ∈ P, q * g * q⁻¹ = h := by
    rw [MulAction.mem_orbit_iff, φ.surjective.exists]
    simp only [hsmul, Subtype.exists, exists_prop]
  rw [relTrace_apply_eq_sum_of_bijective _ hbij, coeff_sum]
  simp only [sum_apply, conjRepresentation_single, hs, coeff_single,
    Finsupp.single_apply]
  rw [Finset.sum_set_coe (f := fun x => if h = x then r else 0), Finset.sum_ite_eq]
  simp only [Set.mem_toFinset, horbit]

end OrbitSum

section Index

variable {R G : Type*} [CommSemiring R] [Group G] {H P L : Subgroup G}
  [(H.subgroupOf P).FiniteIndex]

attribute [local instance] Subgroup.fintypeQuotientOfFiniteIndex

/-- *Traces from subgroups of invertible index.* If $`r |P : H| = 1` in {lean}`R`, then
$`\operatorname{Tr}_H^P(r b) = b` for every $`b \in R[G]^P`. -/
theorem relTrace_inclusion_smul_of_mul_index_eq_one (hHP : H ≤ P) {r : R}
    (hr : r * (H.subgroupOf P).index = 1) (b : conjInvariants R P) :
    relTrace R H P (Subalgebra.inclusion (conjInvariants_anti hHP) (r • b)) = b := by
  rw [relTrace_inclusion hHP, ← Nat.cast_smul_eq_nsmul R, smul_smul, mul_comm, hr, one_smul]

/-- If $`|P : H|` is a unit of {lean}`R`, every element of $`R[G]^P` is a trace from {lean}`H`. -/
theorem relTraceIdeal_eq_top_of_isUnit_index (hHP : H ≤ P)
    (hu : IsUnit ((H.subgroupOf P).index : R)) : relTraceIdeal R hHP = ⊤ := by
  obtain ⟨u, hu⟩ := hu
  refine eq_top_iff.2 fun b _ => (mem_relTraceIdeal_iff hHP).2
    ⟨_, relTrace_inclusion_smul_of_mul_index_eq_one hHP (r := ((u⁻¹ : Rˣ) : R))
      (by rw [← hu, Units.inv_mul]) b⟩

/-- If $`|P : H|` is a unit of {lean}`R`, then
$`\operatorname{Tr}_H^L(R[G]^H) = \operatorname{Tr}_P^L(R[G]^P)` for $`H \le P \le L`. -/
theorem relTraceIdeal_eq_of_isUnit_index (hHP : H ≤ P) (hPL : P ≤ L)
    [(P.subgroupOf L).FiniteIndex] [(H.subgroupOf L).FiniteIndex]
    (hu : IsUnit ((H.subgroupOf P).index : R)) :
    relTraceIdeal R (hHP.trans hPL) = relTraceIdeal R hPL := by
  refine le_antisymm (relTraceIdeal_mono hPL hHP) ?_
  intro x hx
  obtain ⟨a, rfl⟩ := (mem_relTraceIdeal_iff hPL).1 hx
  obtain ⟨b, rfl⟩ := (mem_relTraceIdeal_iff hHP (x := a)).1
    (by rw [relTraceIdeal_eq_top_of_isUnit_index hHP hu]; trivial)
  exact (mem_relTraceIdeal_iff _).2 ⟨b, (relTrace_relTrace hHP hPL b).symm⟩

/-- In characteristic {lean}`p`, if $`H \le P` is a Sylow {lean}`p`-subgroup {lean}`S` of {lean}`P`,
then $`\operatorname{Tr}_H^L(R[G]^H) = \operatorname{Tr}_P^L(R[G]^P)` for $`P \le L`. -/
theorem relTraceIdeal_eq_of_subgroupOf_eq_sylow {p : ℕ} [Fact p.Prime] [CharP R p]
    (hHP : H ≤ P) (hPL : P ≤ L) [(P.subgroupOf L).FiniteIndex] [(H.subgroupOf L).FiniteIndex]
    (S : Sylow p P) (hS : H.subgroupOf P = S) :
    relTraceIdeal R (hHP.trans hPL) = relTraceIdeal R hPL := by
  -- `|P : H| = |P : S|` is prime to `p`, hence a unit of `R`.
  have : (S : Subgroup P).FiniteIndex := hS ▸ inferInstance
  refine relTraceIdeal_eq_of_isUnit_index hHP hPL (isUnit_natCast_of_not_dvd Fact.out ?_)
  rw [hS]
  exact S.not_dvd_index

end Index

/-- In characteristic {lean}`p`, every element of $`R[G]^G` is a trace from a Sylow
{lean}`p`-subgroup {lean}`S`: $`x = \operatorname{Tr}_S^G(|G : S|^{-1} x)`. -/
theorem relTraceIdeal_sylow_eq_top {R G : Type*} [CommSemiring R] [Group G] {p : ℕ}
    [Fact p.Prime] [CharP R p] (S : Sylow p G) [(S : Subgroup G).FiniteIndex] :
    relTraceIdeal R (le_top : (S : Subgroup G) ≤ ⊤) = ⊤ := by
  have := relTraceIdeal_eq_of_subgroupOf_eq_sylow (R := R) (le_top : (S : Subgroup G) ≤ ⊤)
    le_rfl (S.subtype le_top) (S.coe_subtype le_top).symm
  rwa [relTraceIdeal_self] at this

end TauCeti
