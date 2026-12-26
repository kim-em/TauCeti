/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.RepresentationTheory.Invariants
public import Mathlib.RepresentationTheory.Stabilizer
public import Mathlib.RepresentationTheory.Subrepresentation
public import TauCeti.RepresentationTheory.Pi.Basic
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.Algebra.Pointwise.Stabilizer
import Mathlib.Data.Set.Pointwise.Support
import Mathlib.LinearAlgebra.FixedSubmodule
import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic
import Mathlib.RepresentationTheory.Rep.Basic
import TauCeti.RepresentationTheory.Quotient
import scripts.DocRoles

set_option doc.verso true

/-!
# Stabilizers of vectors and subsets in a representation

Mathlib's {module}`Mathlib.RepresentationTheory.Stabilizer` introduces
{name}`Representation.stabilizer` (the stabilizer of v under ρ) and records how it behaves under
zero, scalar multiplication, addition, finite sums, intertwining maps, and conjugation by group
elements. This file supplies structural identities needed to compute vector and subset stabilizers
across standard constructions on representations:

* subrepresentations ({forward}`Subrepresentation.stabilizer_toRepresentation`), injective
  intertwining maps ({forward}`Representation.IntertwiningMap.stabilizer_apply_of_injective`),
  equivalences ({forward}`Representation.Equiv.stabilizer_apply`), and quotients
  ({forward}`Subrepresentation.le_stabilizer_quotient_mk`);
* restriction along a group homomorphism ({forward}`Representation.stabilizer_comp` and
  {forward}`Representation.map_stabilizer_comp_of_surjective`), vectors fixed by all of $`G`
  ({forward}`Representation.stabilizer_eq_top_of_forall`), trivial and subsingleton representations,
  binary and arbitrary products ({forward}`Representation.stabilizer_prod`,
  {forward}`Representation.stabilizer_pi`,
  {forward}`Representation.stabilizer_pi_ofMulAction_quotient_basepoint`), and kernels of tensor
  products and Hom representations ({forward}`Representation.ker_inf_ker_le_ker_tprod`,
  {forward}`Representation.ker_inf_ker_le_ker_linHom`);
* permutation and left regular representations
  ({forward}`Representation.stabilizer_ofMulAction_single`,
  {forward}`Representation.finite_stabilizer_leftRegular`) and trivial subgroup restrictions
  ({forward}`Representation.isTrivial_comp_subtype_iff` and
  {forward}`Representation.le_stabilizer_of_isTrivial_comp_subtype`);
* the Galois-style correspondence
  $`v \in \operatorname{invariants}(\rho|_H) \iff H \le \operatorname{stabilizer}(\rho, v)` linking
  stabilizers to subgroup invariants ({forward}`Representation.mem_invariants_comp_subtype_iff`).

For a vector $`v : V`, the *orbit map* $`G / \operatorname{stabilizer}(\rho, v) \to V`,
$`[g] \mapsto \rho g v` ({forward}`Representation.orbitMap`), is well defined because $`\rho g v`
depends only on the coset $`g(\operatorname{stabilizer}(\rho, v))`. It is equivariant for the action
of $`G` on the cosets by left multiplication ({forward}`Representation.orbitMap_smul`), injective
({forward}`Representation.orbitMap_injective`), and its range is the orbit
$`\{\rho(g)(v) \mid g \in G\}` of $`v` ({forward}`Representation.range_orbitMap`). For a vector
fixed by every element of $`G`, as in a trivial representation, it is constant
({forward}`Representation.orbitMap_eq_self_of_forall`, {forward}`Representation.orbitMap_eq_self`)
on a single coset ({forward}`Representation.subsingleton_quotient_stabilizer_of_forall`,
{forward}`Representation.subsingleton_quotient_stabilizer`). The coadjoint orbit $`G / G_{\nu}` of a
Lie group, with the orbit map of the coadjoint representation, is the main instance.

Let a group $`G` act linearly on an $`R`-module $`M` through $`\rho`. Every element fixing a set
$`s` pointwise fixes the span {name}`Submodule.span` of s over R
({forward}`Representation.biInf_stabilizer_span`), and pulling $`\rho` back along a group
homomorphism pulls back point stabilizers ({forward}`Representation.stabilizer_comp`) and pushes
them forward when surjective ({forward}`Representation.map_stabilizer_comp_of_surjective`).

When $`G` is finite and acts on a vector space $`V` over an infinite field $`K` (without dimension
or characteristic restrictions), the pointwise stabilizer
$`\inf_{w \in U} \operatorname{stabilizer}(\rho, w)` of any subspace $`U` equals
$`\operatorname{stabilizer}(\rho, v)` for a single general-position vector $`v \in U`, via subspace
avoidance ({name}`Submodule.exists_forall_notMem_of_forall_ne_top`).

## Main definitions

* {forward}`Representation.orbitMap`: the orbit map $`G / \operatorname{stabilizer}(\rho, v) \to V`.
* {forward}`Subrepresentation.invariantsToRepresentationCompToInvariants`: the inclusion of the
  invariants of a subrepresentation into the invariants of the ambient representation.

## Main results

* {forward}`Subrepresentation.stabilizer_toRepresentation`
* {forward}`Subrepresentation.mem_invariants_toRepresentation_comp_iff`: a vector of a
  subrepresentation is invariant exactly when it is invariant in the ambient representation.
* {forward}`Representation.IntertwiningMap.stabilizer_apply_of_injective`
* {forward}`Representation.Equiv.stabilizer_apply`
* {forward}`Representation.stabilizer_eq_top_iff_mem_invariants`: the vectors with stabilizer
  $`\top` are the invariants.
* {forward}`Representation.stabilizer_prod`, {forward}`Representation.stabilizer_pi`, and
  {forward}`Representation.stabilizer_pi_ofMulAction_quotient_basepoint`
* {forward}`Representation.stabilizer_directSum`,
  {forward}`Representation.stabilizer_directSum_eq_iInf_support`: stabilizers in direct sums, where
  only the finitely many nonzero components of a vector constrain its stabilizer.
* {forward}`Subrepresentation.le_stabilizer_quotient_mk`
* {forward}`Representation.stabilizer_ofMulAction_single` and
  {forward}`Representation.finite_stabilizer_leftRegular`
* {forward}`Representation.isTrivial_comp_subtype_iff` and
  {forward}`Representation.le_stabilizer_of_isTrivial_comp_subtype`
* {forward}`Representation.mem_invariants_comp_subtype_iff`,
  {forward}`Representation.invariants_comp_subtype_antitone`,
  {forward}`Representation.map_invariants_comp_subtype`: invariants of subgroups, their
  monotonicity, and their transport under conjugation.
* {forward}`Representation.invariantsConjLinearEquiv` restricts the action of $`g` to an equivalence
  from the $`U`-invariants to the $`gUg^{-1}`-invariants. The forward and inverse actions on vectors
  are $`\rho g` and $`\rho g^{-1}`, as given by
  {forward}`Representation.invariantsConjLinearEquiv_apply` and
  {forward}`Representation.invariantsConjLinearEquiv_symm_apply`.
* {forward}`Representation.invariantsTrivialEquiv`: the invariants of a trivial representation,
  restricted to any subgroup, are the whole module.
* {forward}`Representation.le_stabilizer_ofMulAction`
* {forward}`Representation.le_stabilizer_dual`
* {forward}`Representation.orbitMap_smul`, {forward}`Representation.orbitMap_injective`,
  {forward}`Representation.range_orbitMap`, {forward}`Representation.finsum_mem_range_eq_finsum_out`
  and {forward}`Representation.natCard_range_eq_index_stabilizer`: the orbit is in bijection with
  the cosets of the stabilizer.
* {forward}`Representation.biInf_stabilizer_span`: pointwise stabilizer of
  $`\operatorname{span}_R(s)`.
* {forward}`Representation.apply_inclusion_apply_of_mem_normalizer`: an element normalising a
  subgroup preserves the vectors fixed by that subgroup.
* {forward}`Representation.stabilizer_comp`,
  {forward}`Representation.map_stabilizer_comp_of_surjective`,
  {forward}`Representation.comap_mk'_stabilizer_ofQuotient`, and
  {forward}`Representation.map_mk'_stabilizer`: pullback and pushforward of point stabilizers under
  group homomorphisms and quotients.
* {forward}`Representation.exists_mem_stabilizer_eq_biInf` and
  {forward}`Representation.exists_mem_span_stabilizer_eq_biInf`: general-position stabilizer
  witnesses in $`U` and $`\operatorname{span}_K(s)` over an infinite field.

## References

* R. Kane, _Reflection Groups and Invariant Theory_, CMS Books in Mathematics, Springer (2001),
  § 22.1.
-/

public section

open scoped MonoidAlgebra Pointwise

namespace Subrepresentation

/-- The stabilizer of a vector of a subrepresentation is its stabilizer in the ambient
representation. -/
@[simp]
theorem stabilizer_toRepresentation {A G V : Type*} [Semiring A] [Group G]
    [AddCommMonoid V] [Module A V] {ρ : Representation A G V} (ρ' : Subrepresentation ρ)
    (v : ρ'.toSubmodule) : ρ'.toRepresentation.stabilizer v = ρ.stabilizer v := by
  ext g
  rw [Representation.mem_stabilizer, Representation.mem_stabilizer,
    Subrepresentation.toRepresentation_apply_coe]

/-- A vector of a subrepresentation is invariant under {lean}`S.toRepresentation.comp φ` exactly
when it is invariant under {lean}`ρ.comp φ` in the ambient representation. -/
theorem mem_invariants_toRepresentation_comp_iff {A G H V : Type*} [CommRing A] [Group G]
    [Group H] [AddCommGroup V] [Module A V] {ρ : Representation A G V}
    {S : Subrepresentation ρ} {φ : H →* G} {v : S.toSubmodule} :
    v ∈ Representation.invariants (S.toRepresentation.comp φ) ↔
      (v : V) ∈ Representation.invariants (ρ.comp φ) := by
  rw [Representation.mem_invariants, Representation.mem_invariants]
  exact forall_congr' fun _ ↦ Subtype.ext_iff

/-- The inclusion of the vectors of a subrepresentation invariant under
{lean}`S.toRepresentation.comp φ` into the vectors invariant under {lean}`ρ.comp φ`. -/
def invariantsToRepresentationCompToInvariants {A G H V : Type*} [CommRing A] [Group G]
    [Group H] [AddCommGroup V] [Module A V] {ρ : Representation A G V}
    (S : Subrepresentation ρ) (φ : H →* G) :
    Representation.invariants (S.toRepresentation.comp φ) →ₗ[A]
      Representation.invariants (ρ.comp φ) where
  toFun v := ⟨v.val.val, mem_invariants_toRepresentation_comp_iff.1 v.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- {name}`invariantsToRepresentationCompToInvariants` does not change the underlying vector. -/
@[simp]
theorem coe_invariantsToRepresentationCompToInvariants_apply {A G H V : Type*} [CommRing A]
    [Group G] [Group H] [AddCommGroup V] [Module A V] {ρ : Representation A G V}
    (S : Subrepresentation ρ) (φ : H →* G)
    (v : Representation.invariants (S.toRepresentation.comp φ)) :
    (S.invariantsToRepresentationCompToInvariants φ v : V) = v.val.val :=
  (rfl)

/-- Taking the quotient by a subrepresentation can only enlarge the stabilizer of a vector. -/
theorem le_stabilizer_quotient_mk {A G V : Type*} [Ring A] [Group G]
    [AddCommGroup V] [Module A V] {ρ : Representation A G V} (S : Subrepresentation ρ) (v : V) :
    ρ.stabilizer v ≤ S.quotient.stabilizer (Submodule.Quotient.mk v) :=
  Representation.IntertwiningMap.stabilizer_le
    (Rep.mkQ (Rep.of ρ) S.toSubmodule fun g _ hw ↦ S.apply_mem_toSubmodule g hw).hom v

end Subrepresentation

namespace Representation

section Semiring

variable {A G V W : Type*} [Semiring A] [Group G]
  [AddCommMonoid V] [Module A V] [AddCommMonoid W] [Module A W]
  {ρ : Representation A G V} {σ : Representation A G W}

/-- The carrier of {lean}`ρ.stabilizer v` is {lean}`{g : G | ρ g v = v}`. -/
theorem coe_stabilizer (ρ : Representation A G V) (v : V) :
    ((ρ.stabilizer v : Subgroup G) : Set G) = {g : G | ρ g v = v} :=
  (rfl)

/-- The stabilizers of an injective intertwining map agree with those of its source. -/
theorem IntertwiningMap.stabilizer_apply_of_injective (f : ρ.IntertwiningMap σ)
    (hf : Function.Injective f) (v : V) : σ.stabilizer (f v) = ρ.stabilizer v := by
  ext g
  rw [mem_stabilizer, mem_stabilizer, ← f.isIntertwining, hf.eq_iff]

/-- An equivalence of representations preserves the stabilizer of every vector. -/
@[simp]
theorem Equiv.stabilizer_apply (e : Equiv ρ σ) (v : V) : σ.stabilizer (e v) = ρ.stabilizer v :=
  e.toIntertwiningMap.stabilizer_apply_of_injective (EquivLike.injective e) v

/-- A vector fixed by every element of {lean}`G` has stabilizer $`\top`. -/
theorem stabilizer_eq_top_of_forall {v : V} (hv : ∀ g, ρ g v = v) : ρ.stabilizer v = ⊤ :=
  eq_top_iff.2 fun g _ ↦ mem_stabilizer.2 (hv g)

/-- Adding a vector fixed by every element of {lean}`G` does not change the stabilizer. -/
theorem stabilizer_add_of_forall [IsRightCancelAdd V] {ν : V} (hν : ∀ g, ρ g ν = ν) (v : V) :
    ρ.stabilizer (v + ν) = ρ.stabilizer v := by
  ext g
  rw [mem_stabilizer, mem_stabilizer, map_add, hν, add_left_inj]

/-- Every vector in a trivial representation has stabilizer $`\top`. -/
@[simp]
theorem stabilizer_eq_top (ρ : Representation A G V) [ρ.IsTrivial] (v : V) :
    ρ.stabilizer v = ⊤ :=
  stabilizer_eq_top_of_forall fun g ↦ isTrivial_apply ρ g v

/-- Every group element stabilizes every vector of a trivial representation. -/
theorem mem_stabilizer_of_isTrivial (ρ : Representation A G V) [ρ.IsTrivial] (g : G) (v : V) :
    g ∈ ρ.stabilizer v :=
  mem_stabilizer.2 (isTrivial_apply ρ g v)

/-- Every vector in a representation on a subsingleton module has stabilizer $`\top`. -/
@[simp]
theorem stabilizer_eq_top_of_subsingleton (ρ : Representation A G V) [Subsingleton V] (v : V) :
    ρ.stabilizer v = ⊤ := by
  ext g
  simp [Subsingleton.elim (ρ g v) v]

/-- The stabilizer of a pair in a binary product representation is the intersection of the
component stabilizers. -/
@[simp]
theorem stabilizer_prod (ρ : Representation A G V) (σ : Representation A G W) (x : V × W) :
    (ρ.prod σ).stabilizer x = ρ.stabilizer x.fst ⊓ σ.stabilizer x.snd := by
  ext g
  simp [Prod.ext_iff]

/-- The stabilizer of a family in a product representation {lean}`Representation.pi ρ` is the
infimum of the component stabilizers. -/
@[simp]
theorem stabilizer_pi {ι : Type*} {M : ι → Type*} [∀ i, AddCommMonoid (M i)] [∀ i, Module A (M i)]
    (ρ : ∀ i, Representation A G (M i)) (x : ∀ i, M i) :
    (Representation.pi ρ).stabilizer x = ⨅ i, (ρ i).stabilizer (x i) := by
  ext g
  simp [Subgroup.mem_iInf, funext_iff]

/-- The stabilizer of a vector of a direct sum of a family is the intersection of the stabilizers
of its components. -/
@[simp]
theorem stabilizer_directSum {ι : Type*} {V : ι → Type*}
    [∀ i, AddCommMonoid (V i)] [∀ i, Module A (V i)] (ρ : ∀ i, Representation A G (V i))
    (x : DirectSum ι V) :
    (directSum ρ).stabilizer x = ⨅ i, (ρ i).stabilizer (x i) := by
  ext g
  simp [mem_stabilizer, DirectSum.ext_iff]

/-- The stabilizer of a vector of a direct sum of a family is the intersection of the stabilizers
of its finitely many nonzero components. -/
theorem stabilizer_directSum_eq_iInf_support {ι : Type*} [DecidableEq ι] {V : ι → Type*}
    [∀ i, AddCommMonoid (V i)] [∀ i, Module A (V i)] [∀ i (v : V i), Decidable (v ≠ 0)]
    (ρ : ∀ i, Representation A G (V i)) (x : DirectSum ι V) :
    (directSum ρ).stabilizer x = ⨅ i ∈ x.support, (ρ i).stabilizer (x i) := by
  rw [stabilizer_directSum]
  refine le_antisymm (le_iInf₂ fun i _ ↦ iInf_le _ i) (le_iInf fun i ↦ ?_)
  by_cases hi : i ∈ x.support
  · exact iInf₂_le i hi
  · rw [DFinsupp.notMem_support_iff.1 hi]
    exact fun g _ ↦ mem_stabilizer.2 (map_zero _)

section MulAction

variable {X : Type*} [MulAction G X]

/-- In a permutation representation $`A[X]`, the point stabilizer of {lean}`x` fixes every scalar
multiple {lean}`MonoidAlgebra.single x a` of the basis vector at {lean}`x`. -/
theorem le_stabilizer_ofMulAction_single (x : X) (a : A) :
    MulAction.stabilizer G x ≤ (ofMulAction A G X).stabilizer (MonoidAlgebra.single x a) := by
  intro g hg
  rw [mem_stabilizer]
  simp [MulAction.mem_stabilizer_iff.mp hg]

/-- The stabilizer of a basis vector of a permutation representation is the stabilizer of the
point, for nonzero coefficient. -/
@[simp]
theorem stabilizer_ofMulAction_single (x : X) {r : A} (hr : r ≠ 0) :
    (ofMulAction A G X).stabilizer (MonoidAlgebra.single x r) = MulAction.stabilizer G x := by
  ext g
  rw [mem_stabilizer, ofMulAction_single, MonoidAlgebra.single_left_inj hr,
    MulAction.mem_stabilizer_iff]

/-- The stabilizer of the family of basepoint cosets
{lean}`fun i ↦ MonoidAlgebra.single ((1 : G) : G ⧸ H i) (1 : A)` in the product
$`\prod_i A[G / H_i]` of coset permutation representations over a nontrivial semiring is
{lean}`⨅ i, H i`. -/
theorem stabilizer_pi_ofMulAction_quotient_basepoint [Nontrivial A] {ι : Type*}
    (H : ι → Subgroup G) :
    (Representation.pi fun i ↦ ofMulAction A G (G ⧸ H i)).stabilizer
        (fun i ↦ MonoidAlgebra.single ((1 : G) : G ⧸ H i) (1 : A)) =
      ⨅ i, H i := by
  simp only [stabilizer_pi, stabilizer_ofMulAction_single _ one_ne_zero,
    MulAction.stabilizer_quotient]

/-- A subgroup fixing every point of {lean}`X` fixes every vector of the permutation representation
on $`A[X]`. -/
theorem le_stabilizer_ofMulAction {U : Subgroup G}
    (h : ∀ x : X, U ≤ MulAction.stabilizer G x) (v : MonoidAlgebra A X) :
    U ≤ (ofMulAction A G X).stabilizer v := by
  intro g hg
  induction v using MonoidAlgebra.induction_linear with
  | zero => exact mem_stabilizer.2 (map_zero _)
  | add f₁ f₂ h₁ h₂ =>
    exact mem_stabilizer.2 (by rw [map_add, mem_stabilizer.1 h₁, mem_stabilizer.1 h₂])
  | single x r =>
    exact mem_stabilizer.2 (by rw [ofMulAction_single, MulAction.mem_stabilizer_iff.1 (h x hg)])

end MulAction

/-- *Every nonzero vector in the left regular representation has finite stabilizer.* -/
theorem finite_stabilizer_leftRegular {x : A[G]} (hx : x ≠ 0) :
    ((leftRegular A G).stabilizer x : Set G).Finite := by
  have hs₀ : (Function.support x.coeff).Nonempty := by
    simpa using Finsupp.support_nonempty_iff.mpr (MonoidAlgebra.coeff_eq_zero.not.mpr hx)
  refine (MulAction.stabilizer_finite (G := G) hs₀
    (x.coeff.support.finite_toSet.subset fun _ ↦ Finsupp.mem_support_iff.mpr)).subset
    fun g hg ↦ ?_
  rw [SetLike.mem_coe, MulAction.mem_stabilizer_iff, ← support_comp_inv_smul]
  congr 1
  ext y
  simpa [coeff_ofMulAction] using congrArg (fun z : A[G] ↦ z.coeff y) (mem_stabilizer.mp hg)

/-- The restriction of {lean}`ρ` to a subgroup {lean}`H` is trivial if and only if {lean}`H` fixes
every vector of {lean}`V`. -/
theorem isTrivial_comp_subtype_iff (ρ : Representation A G V) (H : Subgroup G) :
    IsTrivial (ρ.comp H.subtype) ↔ ∀ v : V, H ≤ ρ.stabilizer v :=
  ⟨fun h v g hg ↦ LinearMap.congr_fun (h.out ⟨g, hg⟩) v,
    fun h ↦ ⟨fun ⟨_, hg⟩ ↦ LinearMap.ext fun v ↦ h v hg⟩⟩

/-- If the restriction of {lean}`ρ` to a subgroup {lean}`H` is trivial, then {lean}`H` is contained
in the stabilizer of every vector. -/
theorem le_stabilizer_of_isTrivial_comp_subtype (ρ : Representation A G V) (H : Subgroup G)
    [IsTrivial (ρ.comp H.subtype)] (v : V) :
    H ≤ ρ.stabilizer v :=
  (ρ.isTrivial_comp_subtype_iff H).mp ‹_› v

end Semiring

section CommSemiring

variable {A G V : Type*} [CommSemiring A] [Group G] [AddCommMonoid V] [Module A V]
  {ρ : Representation A G V}

/-- A subgroup fixing every vector fixes every linear form in the dual representation. -/
theorem le_stabilizer_dual {U : Subgroup G} (h : ∀ v, U ≤ ρ.stabilizer v)
    (f : Module.Dual A V) : U ≤ ρ.dual.stabilizer f := fun g hg ↦
  mem_stabilizer.2 <| LinearMap.ext fun v ↦ by
    simp only [dual_apply, Module.Dual.transpose_apply, LinearMap.comp_apply,
      mem_stabilizer.1 (h v (inv_mem hg))]

/-- An element acting trivially on both factors acts trivially on their tensor product. -/
theorem ker_inf_ker_le_ker_tprod {W : Type*} [AddCommMonoid W] [Module A W]
    (ρ : Representation A G V) (σ : Representation A G W) : ρ.ker ⊓ σ.ker ≤ (ρ.tprod σ).ker :=
  fun g hg ↦ by simp [MonoidHom.mem_ker.mp hg.1, MonoidHom.mem_ker.mp hg.2]

/-- An element acting trivially on both modules acts trivially on their Hom representation. -/
theorem ker_inf_ker_le_ker_linHom {W : Type*} [AddCommMonoid W] [Module A W]
    (ρ : Representation A G V) (σ : Representation A G W) : ρ.ker ⊓ σ.ker ≤ (ρ.linHom σ).ker :=
  fun g hg ↦ by
    ext f x
    simp [linHom_apply, MonoidHom.mem_ker.mp hg.2, MonoidHom.mem_ker.mp (ρ.ker.inv_mem hg.1)]

end CommSemiring

section CommRing

variable {A G V : Type*} [CommRing A] [Group G] [AddCommGroup V] [Module A V]
  {ρ : Representation A G V}

/-- A vector is invariant under the restriction of {lean}`ρ` to a subgroup {lean}`H` exactly when
{lean}`H` lies in its stabilizer. -/
theorem mem_invariants_comp_subtype_iff {H : Subgroup G} {v : V} :
    v ∈ invariants (ρ.comp H.subtype) ↔ H ≤ ρ.stabilizer v := by
  simp [mem_invariants, IsMemLE.le_iff_mem_imp_mem]

/-- A vector has stabilizer $`\top` exactly when it is invariant. -/
theorem stabilizer_eq_top_iff_mem_invariants {v : V} :
    ρ.stabilizer v = ⊤ ↔ v ∈ ρ.invariants := by
  rw [eq_top_iff, mem_invariants]
  exact ⟨fun h g ↦ mem_stabilizer.1 (h (Subgroup.mem_top g)), fun h g _ ↦ mem_stabilizer.2 (h g)⟩

/-- The invariants of the restriction to a subgroup shrink as the subgroup grows. -/
theorem invariants_comp_subtype_antitone :
    Antitone fun H : Subgroup G ↦ invariants (ρ.comp H.subtype) := fun _ _ hHK _ hv ↦
  mem_invariants_comp_subtype_iff.2 (hHK.trans (mem_invariants_comp_subtype_iff.1 hv))

/-- {lean}`ρ g` maps the invariants of a subgroup {lean}`H` onto the invariants of its conjugate
$`g H g^{-1}`. -/
theorem map_invariants_comp_subtype (g : G) (H : Subgroup G) :
    (invariants (ρ.comp H.subtype)).map (ρ g) =
      invariants (ρ.comp (H.map (MulAut.conj g)).subtype) := by
  ext w
  constructor
  · rintro ⟨v, hv, rfl⟩
    rw [SetLike.mem_coe, mem_invariants_comp_subtype_iff] at hv
    rw [mem_invariants_comp_subtype_iff, stabilizer_conj]
    exact Subgroup.map_mono hv
  · intro hw
    refine ⟨ρ g⁻¹ w, ?_, self_inv_apply ρ g w⟩
    rw [mem_invariants_comp_subtype_iff] at hw
    rw [SetLike.mem_coe, mem_invariants_comp_subtype_iff, stabilizer_conj]
    intro h hh
    exact Subgroup.mem_map.2 ⟨g * h * g⁻¹, hw (Subgroup.mem_map.2 ⟨h, hh, rfl⟩), by
      simp [mul_assoc]⟩

/-- The action of {lean}`g` on a representation {lean}`ρ` identifies the {lean}`U`-invariants with
the $`gUg^{-1}`-invariants, with inverse induced by the action of $`g^{-1}`. -/
noncomputable def invariantsConjLinearEquiv (ρ : Representation A G V) (U : Subgroup G)
    (g : G) :
    invariants (ρ.comp U.subtype) ≃ₗ[A] invariants (ρ.comp (U.map (MulAut.conj g)).subtype) :=
  (LinearMap.GeneralLinearGroup.toLinearEquiv (ρ.asGroupHom g)).ofSubmodules _ _
    (ρ.map_invariants_comp_subtype g U)

/-- On underlying vectors, {name}`invariantsConjLinearEquiv` acts by {lean}`ρ g`. -/
@[simp]
theorem invariantsConjLinearEquiv_apply (ρ : Representation A G V) {U : Subgroup G}
    (g : G) (x : invariants (ρ.comp U.subtype)) :
    (ρ.invariantsConjLinearEquiv U g x : V) = ρ g x := by
  exact LinearEquiv.ofSubmodules_apply _ (ρ.map_invariants_comp_subtype g U) x

/-- On underlying vectors, the inverse of {name}`invariantsConjLinearEquiv` acts by {lean}`ρ g⁻¹`.
-/
@[simp]
theorem invariantsConjLinearEquiv_symm_apply (ρ : Representation A G V) {U : Subgroup G}
    (g : G) (y : invariants (ρ.comp (U.map (MulAut.conj g)).subtype)) :
    ((ρ.invariantsConjLinearEquiv U g).symm y : V) = ρ g⁻¹ y := by
  symm
  apply ρ.inv_apply_eq_iff.mpr
  rw [← invariantsConjLinearEquiv_apply, LinearEquiv.apply_symm_apply]

/-- The invariants of a trivial representation, restricted to any subgroup, are the whole
module. -/
noncomputable def invariantsTrivialEquiv (K : Subgroup G) :
    invariants ((trivial A G V).comp K.subtype) ≃ₗ[A] V :=
  LinearEquiv.ofTop _ (eq_top_iff.2 fun v _ _ ↦ by simp)

@[simp]
theorem invariantsTrivialEquiv_apply (K : Subgroup G)
    (v : invariants ((trivial A G V).comp K.subtype)) : invariantsTrivialEquiv K v = v :=
  (rfl)

@[simp]
theorem coe_invariantsTrivialEquiv_symm_apply (K : Subgroup G) (v : V) :
    ((invariantsTrivialEquiv (A := A) K).symm v : V) = v := by
  rw [← invariantsTrivialEquiv_apply, LinearEquiv.apply_symm_apply]

end CommRing

section OrbitMap

variable {k G V : Type*} [Semiring k] [Group G] [AddCommMonoid V] [Module k V]
  (ρ : Representation k G V) (v : V)

/-- The *orbit map* $`[g] \mapsto \rho g v` from the cosets of the stabilizer of {lean}`v` to
{lean}`V`. It is a bijection onto the orbit of {lean}`v`
({forward}`Representation.orbitMap_injective`, {forward}`Representation.range_orbitMap`). -/
def orbitMap : G ⧸ ρ.stabilizer v → V :=
  Quotient.lift (s := QuotientGroup.leftRel _) (fun g : G ↦ ρ g v) fun g h hgh ↦ by
    have hk : ρ (g⁻¹ * h) v = v := mem_stabilizer.1 (QuotientGroup.leftRel_apply.1 hgh)
    rw [← mul_inv_cancel_left g h, map_mul, mul_apply_eq_comp, hk]

/-- The orbit map sends the coset of {lean}`g` to {lean}`ρ g v`. -/
@[simp]
theorem orbitMap_mk (g : G) : ρ.orbitMap v (g : G ⧸ ρ.stabilizer v) = ρ g v :=
  (rfl)

/-- The orbit map is equivariant for the action of {lean}`G` on the cosets of the stabilizer by left
multiplication. -/
@[simp]
theorem orbitMap_smul (h : G) (x : G ⧸ ρ.stabilizer v) :
    ρ.orbitMap v (h • x) = ρ h (ρ.orbitMap v x) := by
  induction x using QuotientGroup.induction_on with
  | H g => rw [MulAction.Quotient.smul_coe, smul_eq_mul, orbitMap_mk, orbitMap_mk, map_mul,
    mul_apply_eq_comp]

/-- The orbit map is injective: $`\rho g v = \rho h v` exactly when $`g^{-1} h` stabilizes
{lean}`v`. -/
theorem orbitMap_injective : Function.Injective (ρ.orbitMap v) := by
  intro x y hxy
  induction x using QuotientGroup.induction_on with | H g =>
  induction y using QuotientGroup.induction_on with | H h =>
  refine QuotientGroup.eq.2 (mem_stabilizer.2 ?_)
  rw [orbitMap_mk, orbitMap_mk] at hxy
  rw [map_mul, mul_apply_eq_comp, ← hxy, ← mul_apply_eq_comp, ← map_mul, inv_mul_cancel,
    map_one, one_apply_eq_self]

variable {ρ v} in
/-- The orbit map of a vector {lean}`v` fixed by every element of {lean}`G` is constant: every coset
is sent to {lean}`v`. -/
theorem orbitMap_eq_self_of_forall (hv : ∀ g, ρ g v = v) (x : G ⧸ ρ.stabilizer v) :
    ρ.orbitMap v x = v := by
  induction x using QuotientGroup.induction_on with
  | H g => rw [orbitMap_mk, hv]

/-- In a trivial representation the orbit map is constant: every coset is sent to {lean}`v`. -/
@[simp]
theorem orbitMap_eq_self [ρ.IsTrivial] (x : G ⧸ ρ.stabilizer v) : ρ.orbitMap v x = v :=
  orbitMap_eq_self_of_forall (fun g ↦ isTrivial_apply ρ g v) x

variable {ρ v} in
/-- The orbit of a vector {lean}`v` fixed by every element of {lean}`G` is a point: its stabilizer
is $`\top`, so there is only one coset. -/
theorem subsingleton_quotient_stabilizer_of_forall (hv : ∀ g, ρ g v = v) :
    Subsingleton (G ⧸ ρ.stabilizer v) := by
  rw [stabilizer_eq_top_of_forall hv]
  exact QuotientGroup.subsingleton_quotient_top

/-- In a trivial representation the orbit of {lean}`v` is a point: its stabilizer is $`\top`, so
there is only one coset. -/
instance subsingleton_quotient_stabilizer [ρ.IsTrivial] : Subsingleton (G ⧸ ρ.stabilizer v) :=
  subsingleton_quotient_stabilizer_of_forall fun g ↦ isTrivial_apply ρ g v

/-- The range of the orbit map is the orbit $`\{\rho(g)(v) \mid g \in G\}` of {lean}`v`. -/
theorem range_orbitMap : Set.range (ρ.orbitMap v) = Set.range fun g : G ↦ ρ g v :=
  (QuotientGroup.mk_surjective.range_comp (ρ.orbitMap v)).symm

/-- The orbit of {lean}`v` is invariant: {lean}`ρ g w` lies on it exactly when {lean}`w` does. -/
theorem apply_mem_range_orbitMap_iff (g : G) (w : V) :
    ρ g w ∈ Set.range (ρ.orbitMap v) ↔ w ∈ Set.range (ρ.orbitMap v) := by
  refine ⟨fun ⟨x, hx⟩ ↦ ⟨g⁻¹ • x, ?_⟩, fun ⟨x, hx⟩ ↦ ⟨g • x, ?_⟩⟩
  · simp [orbitMap_smul, hx, ← mul_apply_eq_comp, ← map_mul]
  · rw [orbitMap_smul, hx]

/-- The sum over the orbit of {lean}`v` is the sum over the cosets of its stabilizer. -/
theorem finsum_mem_range_eq_finsum_out :
    ∑ᶠ w ∈ Set.range fun g : G ↦ ρ g v, w = ∑ᶠ q : G ⧸ ρ.stabilizer v, ρ q.out v := by
  rw [← range_orbitMap, finsum_mem_range (ρ.orbitMap_injective v)]
  refine finsum_congr fun q ↦ ?_
  conv_lhs => rw [← QuotientGroup.out_eq' q]
  exact ρ.orbitMap_mk v _

/-- *Orbit–stabilizer*: the orbit of {lean}`v` has as many points as the cosets of its stabilizer.
-/
theorem natCard_range_eq_index_stabilizer :
    Nat.card (Set.range fun g : G ↦ ρ g v) = (ρ.stabilizer v).index := by
  rw [← range_orbitMap, Nat.card_range_of_injective (ρ.orbitMap_injective v), Subgroup.index]

end OrbitMap

section Semiring

variable {R G M : Type*} [Semiring R] [Group G] [AddCommMonoid M] [Module R M]
  (ρ : Representation R G M)

/-- The pointwise stabilizer of the {lean}`R`-linear span of {lean}`s` equals the pointwise
stabilizer of {lean}`s`. -/
@[simp] theorem biInf_stabilizer_span (s : Set M) :
    (⨅ v ∈ Submodule.span R s, ρ.stabilizer v) = ⨅ v ∈ s, ρ.stabilizer v := by
  refine le_antisymm (le_iInf₂ fun v hv ↦ iInf₂_le v (Submodule.subset_span hv)) (le_iInf₂ ?_)
  intro v hv
  induction hv using Submodule.span_induction with
  | mem x hx => exact iInf₂_le x hx
  | zero => simp [stabilizer_zero]
  | add x y _ _ ihx ihy => exact (le_inf ihx ihy).trans (ρ.le_stabilizer_add x y)
  | smul r x _ ihx => exact ihx.trans (ρ.le_stabilizer_smul r x)

/-- Pulling a representation back along a group homomorphism {lean}`f` pulls back point stabilizers
by {lean}`Subgroup.comap f`. -/
@[simp] theorem stabilizer_comp {H : Type*} [Group H] (f : H →* G) (v : M) :
    stabilizer (ρ.comp f) v = (ρ.stabilizer v).comap f := rfl

/-- Pushing forward the stabilizer of {lean}`v` in {lean}`ρ.comp f` along a surjective group
homomorphism {lean}`f` recovers {lean}`ρ.stabilizer v`. -/
theorem map_stabilizer_comp_of_surjective {H : Type*} [Group H] {f : H →* G}
    (hf : Function.Surjective f) (v : M) :
    (stabilizer (ρ.comp f) v).map f = ρ.stabilizer v := by
  rw [ρ.stabilizer_comp f v, Subgroup.map_comap_eq_self_of_surjective hf]

/-- Pulling back the stabilizer of {lean}`v` in a quotient by a trivially acting normal subgroup
recovers {lean}`ρ.stabilizer v`. -/
@[simp] theorem comap_mk'_stabilizer_ofQuotient (S : Subgroup G) [S.Normal]
    [IsTrivial (ρ.comp S.subtype)] (v : M) :
    ((ρ.ofQuotient S).stabilizer v).comap (QuotientGroup.mk' S) = ρ.stabilizer v := by
  rw [← (ρ.ofQuotient S).stabilizer_comp (QuotientGroup.mk' S) v, ρ.ofQuotient_comp_mk' S]

/-- Pushing {lean}`ρ.stabilizer v` forward along the quotient by a trivially acting normal subgroup
gives the stabilizer of {lean}`v` in the quotient representation. -/
@[simp] theorem map_mk'_stabilizer (S : Subgroup G) [S.Normal]
    [IsTrivial (ρ.comp S.subtype)] (v : M) :
    (ρ.stabilizer v).map (QuotientGroup.mk' S) = (ρ.ofQuotient S).stabilizer v := by
  simpa only [ρ.ofQuotient_comp_mk' S] using
    (ρ.ofQuotient S).map_stabilizer_comp_of_surjective (QuotientGroup.mk'_surjective S) v

/-- *Fixed vectors of a normalised subgroup are stable.* Let $`H' \le H` be subgroups of {lean}`G`
and {lean}`σ` a representation of {lean}`H`. If $`\gamma \in H` normalises {lean}`H'`, then
$`\sigma(\gamma)` maps the vectors fixed by {lean}`H'` to vectors fixed by {lean}`H'`:
$`\eta \gamma x = \gamma (\gamma^{-1} \eta \gamma) x` with $`\gamma^{-1} \eta \gamma \in H'`. Unlike
{name}`Representation.le_comap_invariants`, this needs neither a normal subgroup nor additive
inverses. -/
theorem apply_inclusion_apply_of_mem_normalizer {H H' : Subgroup G} (h : H' ≤ H)
    (σ : Representation R H M) {γ : H} (hγ : (γ : G) ∈ Subgroup.normalizer (H' : Set G)) {x : M}
    (hx : ∀ η : H', σ (Subgroup.inclusion h η) x = x) (η : H') :
    σ (Subgroup.inclusion h η) (σ γ x) = σ γ x := by
  have hc : (γ : G)⁻¹ * η * γ ∈ H' := (Subgroup.mem_normalizer_iff''.1 hγ η).1 η.property
  have hη : Subgroup.inclusion h η * γ = γ * Subgroup.inclusion h ⟨_, hc⟩ :=
    Subtype.ext <| by simp [mul_assoc]
  rw [← mul_apply_eq_comp, ← map_mul, hη, map_mul, mul_apply_eq_comp, hx]

end Semiring

section InfiniteField

variable {K G V : Type*} [Field K] [Infinite K] [Group G] [Finite G]
  [AddCommGroup V] [Module K V] (ρ : Representation K G V)

/-- *General-position witness for a subspace stabilizer.* When a finite group {lean}`G` acts
linearly on a vector space {lean}`V` over an infinite field {lean}`K`, every subspace {lean}`U`
contains a vector $`v \in U` whose stabilizer equals the pointwise stabilizer
{lean}`⨅ w ∈ U, ρ.stabilizer w` of {lean}`U`. -/
theorem exists_mem_stabilizer_eq_biInf (U : Submodule K V) :
    ∃ v ∈ U, ρ.stabilizer v = ⨅ w ∈ U, ρ.stabilizer w := by
  classical
  set H : Subgroup G := ⨅ w ∈ U, ρ.stabilizer w
  let p : {g : G // g ∉ H} → Submodule K U := fun g ↦ (ρ g.val).fixedSubmodule.comap U.subtype
  have hp (g : {g : G // g ∉ H}) : p g ≠ ⊤ := fun htop ↦ g.property <|
    Subgroup.mem_iInf.mpr fun w ↦ Subgroup.mem_iInf.mpr fun hw ↦ by
      simpa [p] using (htop ▸ Submodule.mem_top : (⟨w, hw⟩ : U) ∈ p g)
  obtain ⟨u, hu⟩ := Submodule.exists_forall_notMem_of_forall_ne_top p hp
  refine ⟨u.val, u.property, le_antisymm (fun g hg ↦ ?_) (iInf₂_le u.val u.property)⟩
  by_contra hgH
  exact hu ⟨g, hgH⟩ (by simpa [p] using hg)

/-- *General-position witness for a set stabilizer.* Over an infinite field, the pointwise
stabilizer of any subset {lean}`s` of a representation of a finite group equals the stabilizer of a
single vector in {lean}`Submodule.span K s`. -/
theorem exists_mem_span_stabilizer_eq_biInf (s : Set V) :
    ∃ v ∈ Submodule.span K s, ρ.stabilizer v = ⨅ w ∈ s, ρ.stabilizer w := by
  obtain ⟨v, hv, hstab⟩ := ρ.exists_mem_stabilizer_eq_biInf (Submodule.span K s)
  exact ⟨v, hv, hstab.trans (ρ.biInf_stabilizer_span s)⟩

end InfiniteField

end Representation
