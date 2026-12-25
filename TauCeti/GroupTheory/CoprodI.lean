/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.CoprodI
public import Mathlib.GroupTheory.Coprod.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Isomorphisms of free products of monoids

A family of isomorphisms $`M(i) \simeq_{*} N(i)` induces an isomorphism
$`\operatorname{CoprodI}(M) \simeq_{*} \operatorname{CoprodI}(N)` of the free products, acting on
each factor by the given isomorphism. This is the indexed counterpart of Mathlib's
{name}`MulEquiv.coprodCongr` for the free product of two monoids. It is used to rewrite a free
product of fundamental groups one factor at a time, for instance to recognise the fundamental group
of a wedge of circles as a free group. Reindexing a family along an equivalence
$`e : \iota \simeq \kappa` likewise induces {forward}`MulEquiv.coprodICongrLeft`.

The free product of a family of two monoids indexed by {name}`Bool` or {lean}`Fin 2` is the binary
free product {name}`Monoid.Coprod` of its two members, by the isomorphism matching the canonical
inclusions.

A free product of trivial monoids is trivial; in particular, so is the free product of an empty
family. The free product of a family indexed by a type with a unique element is that single monoid.
A trivial member of a family indexed by {forward_lean}`Option ι`, at the index {name}`none`, can be
dropped from the free product; more generally, so can all the members outside a predicate when they
are trivial. Dropping them does not change whether homomorphisms on the factors, together with a
homomorphism on one more monoid, induce a bijection from the free product, which is how free product
decompositions with trivial factors are trimmed to their nontrivial factors.

## Main declarations

* {forward}`MulEquiv.coprodICongr`: the isomorphism of free products induced by a family of
  isomorphisms.
* {forward}`MulEquiv.coprodICongrLeft`, {forward}`Monoid.CoprodI.lift_comp_coprodICongrLeft`: the
  isomorphism of free products induced by reindexing along an equivalence of index types, and lift
  transport.
* {forward}`Monoid.CoprodI.boolEquivCoprod`:
  $`\operatorname{CoprodI}(M) \simeq_{*} \operatorname{Coprod}(M(\mathrm{false}), M(\mathrm{true}))`
  for a family $`M` indexed by {name}`Bool`.
* {forward}`Monoid.CoprodI.coprodLift_injective_iff`: for a family $`M` indexed by {name}`Bool`,
  homomorphisms $`f(i)` from $`M(i)` to $`N` induce an injective homomorphism from
  $`\operatorname{Coprod}(M(\mathrm{false}), M(\mathrm{true}))` to $`N` if and only if they induce
  an injective homomorphism from $`\operatorname{CoprodI}(M)` to $`N`.
* {forward}`Monoid.CoprodI.finTwoEquivCoprod`,
  {forward}`Monoid.CoprodI.lift_comp_finTwoEquivCoprod_symm`:
  $`\operatorname{CoprodI}(M) \simeq_{*} \operatorname{Coprod}(M(0), M(1))` for a family $`M`
  indexed by {lean}`Fin 2`, and lift transport.
* {forward}`Monoid.CoprodI.instUnique`: the free product of a family of trivial monoids is trivial.
* {forward}`Monoid.CoprodI.instUniqueOfIsEmpty`: the free product of an empty family is trivial.
* {forward}`MulEquiv.coprodIUnique`: the free product of a family indexed by a type with a unique
  element is isomorphic to the monoid at the single index.
* {forward}`Monoid.CoprodI.optionEquivOfSubsingleton`:
  $`\operatorname{CoprodI}(M) \simeq_{*} \operatorname{CoprodI}(i \mapsto M(\operatorname{some}(i)))`
  for a family $`M` indexed by {forward_lean}`Option ι` whose member at {name}`none` is trivial.
* {forward}`Monoid.CoprodI.subtypeEquivOfSubsingleton`:
  $`\operatorname{CoprodI}(M) \simeq_{*} \operatorname{CoprodI}(i : \{i \mid p(i)\} \mapsto M(i))`
  for a family $`M` whose members outside $`p` are trivial.
* {forward}`Monoid.Coprod.lift_coprodI_lift_subtype_bijective_iff`: such trivial members can be
  dropped from a bijective homomorphism $`(\ast_i M_i) \ast H \to N`.
-/

public section

open Monoid

namespace Monoid.CoprodI

variable {ι : Type*} (M : ι → Type*) [∀ i, Monoid (M i)]

/-- The free product of a family of trivial monoids is trivial. -/
instance instUnique [∀ i, Subsingleton (M i)] : Unique (CoprodI M) where
  default := 1
  uniq x := DFunLike.congr_fun (ext_hom (.id _) 1 fun _ ↦ Subsingleton.elim _ _) x

/-- The free product of an empty family of monoids is trivial. -/
instance instUniqueOfIsEmpty [IsEmpty ι] : Unique (CoprodI M) :=
  have : ∀ i, Subsingleton (M i) := isEmptyElim
  inferInstance

variable {M}

/-- Casting an element of {lean}`M i` along an index equality $`h : i = j` does not change its image
under {name}`Monoid.CoprodI.of`. -/
@[simp]
theorem of_cast {i j : ι} (h : i = j) (x : M i) :
    of (M := M) (i := j) (cast (congrArg M h) x) = of (M := M) (i := i) x := by
  subst h
  rfl

end Monoid.CoprodI

namespace MulEquiv

variable {ι : Type*} {M N : ι → Type*} [∀ i, Monoid (M i)] [∀ i, Monoid (N i)]

/-- A family of isomorphisms of monoids $`M(i) \simeq_{*} N(i)` induces an isomorphism of their free
products, acting on the $`i`-th factor by the $`i`-th isomorphism. -/
def coprodICongr (e : ∀ i, M i ≃* N i) : CoprodI M ≃* CoprodI N :=
  MonoidHom.toMulEquiv (CoprodI.lift fun i => CoprodI.of.comp (e i).toMonoidHom)
    (CoprodI.lift fun i => CoprodI.of.comp (e i).symm.toMonoidHom)
    (by ext; simp) (by ext; simp)

@[simp]
theorem coprodICongr_apply_of (e : ∀ i, M i ≃* N i) {i : ι} (m : M i) :
    coprodICongr e (CoprodI.of m) = CoprodI.of (e i m) :=
  CoprodI.lift_of _ _

@[simp]
theorem coprodICongr_symm (e : ∀ i, M i ≃* N i) :
    (coprodICongr e).symm = coprodICongr fun i => (e i).symm :=
  (rfl)

/-- Reindexing the index type of an indexed free product along an equivalence
$`e : \iota \simeq \kappa` induces an isomorphism {lean}`CoprodI (fun i => M (e i)) ≃* CoprodI M`.
-/
def coprodICongrLeft {ι κ : Type*} (M : κ → Type*) [∀ k, Monoid (M k)] (e : ι ≃ κ) :
    CoprodI (fun i => M (e i)) ≃* CoprodI M :=
  MonoidHom.toMulEquiv
    (CoprodI.lift fun i => CoprodI.of (i := e i))
    (CoprodI.lift fun k =>
      (CoprodI.of (M := fun i => M (e i)) (i := e.symm k)).comp
        (MulEquiv.cast (e.apply_symm_apply k).symm).toMonoidHom)
    (by ext i x; simp)
    (by ext k m; simp)

/-- Evaluating {lean}`coprodICongrLeft M e` on {lean}`CoprodI.of (M := fun i => M (e i)) (i := i) m`
yields {lean}`CoprodI.of (i := e i) m`. -/
@[simp]
theorem coprodICongrLeft_apply_of {ι κ : Type*} (M : κ → Type*) [∀ k, Monoid (M k)]
    (e : ι ≃ κ) {i : ι} (m : M (e i)) :
    coprodICongrLeft M e (CoprodI.of (M := fun i => M (e i)) m) = CoprodI.of (i := e i) m :=
  CoprodI.lift_of _ _

/-- Evaluating the inverse of {lean}`coprodICongrLeft M e` on {lean}`CoprodI.of (i := k) m` casts
{lean}`m` along {lean}`e.apply_symm_apply k` into the factor at {lean}`e.symm k`. -/
@[simp]
theorem coprodICongrLeft_symm_apply_of {ι κ : Type*} (M : κ → Type*) [∀ k, Monoid (M k)]
    (e : ι ≃ κ) {k : κ} (m : M k) :
    (coprodICongrLeft M e).symm (CoprodI.of (i := k) m) =
      CoprodI.of (M := fun i => M (e i)) (i := e.symm k)
        (MulEquiv.cast (e.apply_symm_apply k).symm m) :=
  CoprodI.lift_of _ _

variable (M) [Unique ι]

/-- The free product of a family of monoids indexed by a type with a unique element is
isomorphic to the monoid at the single index. -/
def coprodIUnique : CoprodI M ≃* M default :=
  MonoidHom.toMulEquiv (CoprodI.lift <| Pi.mulSingle default (.id _)) CoprodI.of
    (CoprodI.ext_hom _ _ fun i => by obtain rfl := Unique.eq_default i; ext; simp)
    (by ext; simp)

@[simp]
theorem coprodIUnique_apply_of (m : M default) : coprodIUnique M (CoprodI.of m) = m := by
  simp [coprodIUnique]

@[simp]
theorem coprodIUnique_symm_apply (m : M default) : (coprodIUnique M).symm m = CoprodI.of m :=
  (rfl)

end MulEquiv

namespace Monoid.CoprodI

/-- Under {name}`MulEquiv.coprodICongrLeft`, the homomorphism
{lean}`CoprodI (fun i => M (e i)) →* N` induced by {lean}`CoprodI.lift f` on {lean}`CoprodI M` is
{lean}`CoprodI.lift (fun i => f (e i))`. -/
@[simp]
theorem lift_comp_coprodICongrLeft {ι κ : Type*} (M : κ → Type*) [∀ k, Monoid (M k)]
    (e : ι ≃ κ) {N : Type*} [Monoid N] (f : ∀ k, M k →* N) :
    (lift f).comp (MulEquiv.coprodICongrLeft M e : CoprodI (fun i => M (e i)) →* CoprodI M) =
      lift fun i => f (e i) := by
  ext i m
  simp

section Bool

variable (M : Bool → Type*) [∀ i, Monoid (M i)]

/-- The free product of a family of monoids indexed by {name}`Bool` is the free product of its two
members: the inclusion of {lean}`M false` corresponds to {name}`Monoid.Coprod.inl` and that of
{lean}`M true` to {name}`Monoid.Coprod.inr`. -/
def boolEquivCoprod : CoprodI M ≃* Coprod (M false) (M true) :=
  MonoidHom.toMulEquiv
    (lift fun
      | false => Coprod.inl
      | true => Coprod.inr)
    (Coprod.lift (of (i := false)) (of (i := true)))
    (by ext i x; cases i <;> simp) (by ext <;> simp)

variable {M}

@[simp]
theorem boolEquivCoprod_of_false (x : M false) : boolEquivCoprod M (of x) = Coprod.inl x :=
  lift_of _ _

@[simp]
theorem boolEquivCoprod_of_true (x : M true) : boolEquivCoprod M (of x) = Coprod.inr x :=
  lift_of _ _

@[simp]
theorem boolEquivCoprod_symm_inl (x : M false) : (boolEquivCoprod M).symm (Coprod.inl x) = of x :=
  Coprod.lift_apply_inl (of (i := false)) (of (i := true)) x

@[simp]
theorem boolEquivCoprod_symm_inr (x : M true) : (boolEquivCoprod M).symm (Coprod.inr x) = of x :=
  Coprod.lift_apply_inr (of (i := false)) (of (i := true)) x

variable {N : Type*} [Monoid N] (f : ∀ i, M i →* N)

/-- Under {name}`boolEquivCoprod`, the homomorphism {lean}`CoprodI M →* N` induced by homomorphisms
$`f(i)` on the two factors is {lean}`Monoid.Coprod.lift (f false) (f true)`. -/
@[simp]
theorem lift_comp_boolEquivCoprod_symm :
    (lift f).comp ((boolEquivCoprod M).symm : Coprod (M false) (M true) →* CoprodI M) =
      Coprod.lift (f false) (f true) := by
  ext <;> simp

@[simp]
theorem lift_boolEquivCoprod_symm (x : Coprod (M false) (M true)) :
    lift f ((boolEquivCoprod M).symm x) = Coprod.lift (f false) (f true) x :=
  DFunLike.congr_fun (lift_comp_boolEquivCoprod_symm f) x

/-- The homomorphism {lean}`Monoid.Coprod (M false) (M true) →* N` induced by homomorphisms $`f(i)`
on the two factors is injective if and only if the homomorphism {lean}`CoprodI M →* N` they induce
is.
-/
theorem coprodLift_injective_iff :
    Function.Injective (Coprod.lift (f false) (f true)) ↔ Function.Injective (lift f) := by
  rw [← lift_comp_boolEquivCoprod_symm, MonoidHom.coe_comp, MonoidHom.coe_ofClass]
  exact EquivLike.injective_comp _ _

end Bool

section FinTwo

variable (M : Fin 2 → Type*) [∀ i, Monoid (M i)]

/-- The free product of a family of monoids indexed by {lean}`Fin 2` is the free product of its two
members: the inclusion of {lean}`M 0` corresponds to {name}`Monoid.Coprod.inl` and that of
{lean}`M 1` to {name}`Monoid.Coprod.inr`. -/
def finTwoEquivCoprod : CoprodI M ≃* Coprod (M 0) (M 1) :=
  (MulEquiv.coprodICongrLeft M finTwoEquiv.symm).symm.trans
    (boolEquivCoprod fun b => M (finTwoEquiv.symm b))

variable {M}

/-- The inverse of {name}`finTwoEquivCoprod` maps {name}`Coprod.inl` to the canonical inclusion of
{lean}`M 0`. -/
@[simp]
theorem finTwoEquivCoprod_symm_inl (x : M 0) :
    (finTwoEquivCoprod M).symm (Coprod.inl x) = of x :=
  (congrArg (MulEquiv.coprodICongrLeft M finTwoEquiv.symm)
    (boolEquivCoprod_symm_inl (M := fun b => M (finTwoEquiv.symm b)) x)).trans
    (MulEquiv.coprodICongrLeft_apply_of M finTwoEquiv.symm (i := false) x)

/-- The inverse of {name}`finTwoEquivCoprod` maps {name}`Coprod.inr` to the canonical inclusion of
{lean}`M 1`. -/
@[simp]
theorem finTwoEquivCoprod_symm_inr (x : M 1) :
    (finTwoEquivCoprod M).symm (Coprod.inr x) = of x :=
  (congrArg (MulEquiv.coprodICongrLeft M finTwoEquiv.symm)
    (boolEquivCoprod_symm_inr (M := fun b => M (finTwoEquiv.symm b)) x)).trans
    (MulEquiv.coprodICongrLeft_apply_of M finTwoEquiv.symm (i := true) x)

/-- {name}`finTwoEquivCoprod` maps the canonical inclusion of {lean}`M 0` to {name}`Coprod.inl`. -/
@[simp]
theorem finTwoEquivCoprod_of_zero (x : M 0) : finTwoEquivCoprod M (of x) = Coprod.inl x := by
  rw [← finTwoEquivCoprod_symm_inl, MulEquiv.apply_symm_apply]

/-- {name}`finTwoEquivCoprod` maps the canonical inclusion of {lean}`M 1` to {name}`Coprod.inr`. -/
@[simp]
theorem finTwoEquivCoprod_of_one (x : M 1) : finTwoEquivCoprod M (of x) = Coprod.inr x := by
  rw [← finTwoEquivCoprod_symm_inr, MulEquiv.apply_symm_apply]

variable {N : Type*} [Monoid N] (f : ∀ i, M i →* N)

/-- Under {name}`finTwoEquivCoprod`, the homomorphism {lean}`CoprodI M →* N` induced by
homomorphisms $`f(i)` on the two factors is {lean}`Monoid.Coprod.lift (f 0) (f 1)`. -/
@[simp]
theorem lift_comp_finTwoEquivCoprod_symm :
    (lift f).comp ((finTwoEquivCoprod M).symm : Coprod (M 0) (M 1) →* CoprodI M) =
      Coprod.lift (f 0) (f 1) := by
  ext <;> simp

end FinTwo

end Monoid.CoprodI

namespace Monoid.CoprodI

variable {ι : Type*} (M : Option ι → Type*) [∀ o, Monoid (M o)] [Subsingleton (M none)]

/-- The free product of a family of monoids indexed by {lean}`Option ι` whose member at {name}`none`
is trivial is the free product of its members at {forward_lean}`some i`: the factor at {name}`none`
goes to $`1` and the factor at {forward_lean}`some i` to the factor at $`i`. -/
def optionEquivOfSubsingleton : CoprodI M ≃* CoprodI fun i => M (some i) :=
  MonoidHom.toMulEquiv
    (lift fun
      | none => 1
      | some i => of (M := fun j => M (some j)) (i := i))
    (lift fun i => of (i := some i))
    (by
      ext (_ | _) m
      · simp [Subsingleton.elim m 1]
      · simp)
    (by ext; simp)

variable {M}

@[simp]
theorem optionEquivOfSubsingleton_of_none (m : M none) :
    optionEquivOfSubsingleton M (of m) = 1 := by
  simp [Subsingleton.elim m 1]

@[simp]
theorem optionEquivOfSubsingleton_of_some {i : ι} (m : M (some i)) :
    optionEquivOfSubsingleton M (of m) = of (i := i) m :=
  lift_of ..

@[simp]
theorem optionEquivOfSubsingleton_symm_of {i : ι} (m : M (some i)) :
    (optionEquivOfSubsingleton M).symm (of (i := i) m) = of m :=
  lift_of ..

end Monoid.CoprodI

namespace Monoid.CoprodI

variable {ι : Type*} (M : ι → Type*) [∀ i, Monoid (M i)] (p : ι → Prop)

open scoped Classical in
/-- The free product of a family of monoids whose members outside a predicate {lean}`p` are trivial
is the free product of its members satisfying {lean}`p`: a factor outside {lean}`p` goes to $`1` and
the factor at $`i` with $`p(i)` to the factor at $`\langle i, \_\rangle`. -/
noncomputable def subtypeEquivOfSubsingleton (h : ∀ i, ¬p i → Subsingleton (M i)) :
    CoprodI M ≃* CoprodI fun i : {i // p i} => M i :=
  MonoidHom.toMulEquiv
    (lift fun i => if hi : p i then of (M := fun i : {i // p i} => M i) (i := ⟨i, hi⟩) else 1)
    (lift fun i => of (i := i.val))
    (by
      ext i m
      by_cases hi : p i
      · simp [hi]
      · have := h i hi
        simp [Subsingleton.elim m 1])
    (by ext i m; simp [i.property])

variable {M p} {h : ∀ i, ¬p i → Subsingleton (M i)}

@[simp]
theorem subtypeEquivOfSubsingleton_of {i : ι} (hi : p i) (m : M i) :
    subtypeEquivOfSubsingleton M p h (of m) =
      of (M := fun i : {i // p i} => M i) (i := ⟨i, hi⟩) m := by
  simp [subtypeEquivOfSubsingleton, hi]

@[simp]
theorem subtypeEquivOfSubsingleton_of_not {i : ι} (hi : ¬p i) (m : M i) :
    subtypeEquivOfSubsingleton M p h (of m) = 1 := by
  have := h i hi
  simp [Subsingleton.elim m 1]

@[simp]
theorem subtypeEquivOfSubsingleton_symm_of {i : {i // p i}} (m : M i) :
    (subtypeEquivOfSubsingleton M p h).symm (of m) = of (i := i.val) m := by
  simp [subtypeEquivOfSubsingleton]

variable (h) in
/-- Under {name}`subtypeEquivOfSubsingleton`, the homomorphism {lean}`CoprodI M →* N` induced by
homomorphisms $`f(i)` on the factors is induced by the $`f(i)` with $`p(i)`. -/
@[simp]
theorem lift_comp_subtypeEquivOfSubsingleton {N : Type*} [Monoid N] (f : ∀ i, M i →* N) :
    (lift fun i : {i // p i} => f i).comp (subtypeEquivOfSubsingleton M p h : _ →* _) = lift f := by
  ext i m
  by_cases hi : p i
  · simp [hi]
  · have := h i hi
    simp [Subsingleton.elim m 1]

end Monoid.CoprodI

namespace Monoid.Coprod

variable {ι : Type*} {M : ι → Type*} [∀ i, Monoid (M i)] {p : ι → Prop} {H N : Type*} [Monoid H]
  [Monoid N]

/-- If the members of a family of monoids outside a predicate {lean}`p` are trivial, then
homomorphisms $`f(i)` from $`M(i)` to $`N` and {lean}`F : H →* N` induce a bijection
$`(\ast_i M_i) \ast H \to N` exactly when the $`f(i)` with $`p(i)` and {lean}`F` do. -/
theorem lift_coprodI_lift_subtype_bijective_iff (h : ∀ i, ¬p i → Subsingleton (M i))
    (f : ∀ i, M i →* N) (F : H →* N) :
    Function.Bijective (lift (CoprodI.lift fun i : {i // p i} => f i) F) ↔
      Function.Bijective (lift (CoprodI.lift f) F) := by
  let ψ := CoprodI.subtypeEquivOfSubsingleton M p h
  have key : lift (CoprodI.lift f) F = (lift (CoprodI.lift fun i : {i // p i} => f i) F).comp
      (MulEquiv.coprodCongr ψ (MulEquiv.refl H)).toMonoidHom := by
    ext i m
    · simp only [MonoidHom.comp_apply, lift_apply_inl, MulEquiv.coe_toMonoidHom,
        MulEquiv.coprodCongr_apply, map_apply_inl]
      exact (DFunLike.congr_fun (CoprodI.lift_comp_subtypeEquivOfSubsingleton h f) _).symm
    · simp
  rw [key, MonoidHom.coe_comp, MulEquiv.coe_toMonoidHom,
    Function.Bijective.of_comp_iff _ (MulEquiv.bijective _)]

end Monoid.Coprod
