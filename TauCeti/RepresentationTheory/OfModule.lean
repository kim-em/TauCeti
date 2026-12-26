/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Character
import TauCeti.LinearAlgebra.Trace.Pi
import TauCeti.RepresentationTheory.Subrepresentation
import scripts.DocRoles

set_option doc.verso true

/-!
# The representation carried by a $`k[G]`-module

Mathlib's {name (full := Representation.ofModule')}`Representation.ofModule'` applied to $`M` reads
a $`k[G]`-module $`M` whose $`k`-module structure is already the restriction of its $`k[G]`-module
structure as a representation of $`G` on $`M` itself, rather than on a type synonym. That is the
convenient form -- a left ideal, say, stays a left ideal -- but nothing is recorded about it, so the
general theory of representations, which runs on the type synonym
{name (full := Representation.asModule)}`asModule` of a representation, cannot be applied to it.

This file records what is needed to pass between the two. The algebra map of
{name (full := Representation.ofModule')}`ofModule'` applied to $`M` is the given action
({forward}`TauCeti.Representation.asAlgebraHom_ofModule'`), so
{name (full := Representation.asModule)}`asModule` of
{name (full := Representation.ofModule')}`ofModule'` applied to $`M` is $`M` again, with the same
$`k[G]`-action ({forward}`TauCeti.Representation.ofModule'AsModuleEquiv`). Consequently
{name (full := Representation.ofModule')}`ofModule'` applied to $`M` is irreducible exactly when
$`M` is a simple $`k[G]`-module ({forward}`TauCeti.Representation.isIrreducible_ofModule'_iff`),
which is how a module built by hand -- a left ideal, for instance -- is recognised as an irreducible
representation. That last statement is stated here, beside the comparison of modules it is read off
from, rather than among the self-contained criteria of
{module -checked}`TauCeti.RepresentationTheory.Irreducible`, which say nothing about where the
representation came from.

The action of $`G` on a $`k[G]`-module $`M` also commutes with every $`k[G]`-linear endomorphism, so
it is a representation over the ring $`\operatorname{End}_{k[G]}(M)`
({forward}`TauCeti.Representation.ofModuleEnd`). Its subrepresentations are $`k[G]`-submodules
({forward}`TauCeti.Representation.ofModuleEnd_smul_mem`), so it is irreducible when $`M` is simple
({forward}`TauCeti.Representation.isSimpleOrder_subrepresentation_ofModuleEnd`).

Characters are read off in the same spirit: the character of
{name (full := Representation.ofModule')}`ofModule'` of a finite product of $`k[G]`-modules is the
sum of the characters of the factors ({forward}`TauCeti.Representation.char_ofModule'_pi`), and a
factor
{name (full := Representation.asModule)}`asModule` of $`\rho` contributes the character of $`\rho`
itself ({forward}`Representation.char_ofModule'_asModule`). Together they compute the character of a
direct sum of representations assembled as a $`k[G]`-module.

## Main results

* {forward}`TauCeti.Representation.ofModule'_apply`: a group element acts by the corresponding
  group-algebra basis element.
* {forward}`TauCeti.Representation.asAlgebraHom_ofModule'`: the algebra map of
  {name (full := Representation.ofModule')}`ofModule'` applied to $`M` is the action of $`k[G]` on
  $`M`.
* {forward}`TauCeti.Representation.ofModule'AsModuleEquiv`:
  {name (full := Representation.asModule)}`asModule` of
  {name (full := Representation.ofModule')}`ofModule'` applied to $`M` is $`M` as a $`k[G]`-module.
* {forward}`TauCeti.Representation.isIrreducible_ofModule'_iff`:
  {name (full := Representation.ofModule')}`ofModule'` applied to $`M` is irreducible exactly when
  $`M` is simple.
* {forward}`TauCeti.Representation.ofModuleEnd`: the action of $`G` on a $`k[G]`-module $`M`, over
  $`\operatorname{End}_{k[G]}(M)`.
* {forward}`TauCeti.Representation.ofModuleEnd_smul_mem`: the subrepresentations of
  {forward}`TauCeti.Representation.ofModuleEnd` applied to $`k`, $`G` and $`M` are
  $`k[G]`-submodules.
* {forward}`TauCeti.Representation.isSimpleOrder_subrepresentation_ofModuleEnd`:
  {forward}`TauCeti.Representation.ofModuleEnd` applied to $`k`, $`G` and $`M` is irreducible when
  $`M` is simple.
* {forward}`TauCeti.Representation.char_ofModule'_pi`: the character of
  {name (full := Representation.ofModule')}`ofModule'` of a finite product is the sum of the
  characters of the factors.
* {forward}`Representation.char_ofModule'_asModule`: the character of
  {name (full := Representation.ofModule')}`ofModule'` applied to
  {name (full := Representation.asModule)}`asModule` of $`\rho` is the character of $`\rho`.
-/

public section

namespace TauCeti

namespace Representation

open scoped MonoidAlgebra

section Semiring

variable {k G : Type*} [CommSemiring k] [Monoid G]
variable (M : Type*) [AddCommMonoid M] [Module k M] [Module k[G] M] [IsScalarTower k k[G] M]

/-- A group element acts on {name (full := Representation.ofModule')}`Representation.ofModule'`
applied to $`M` through the corresponding group-algebra basis element. -/
@[simp]
theorem ofModule'_apply (g : G) (x : M) :
    _root_.Representation.ofModule' (k := k) (G := G) M g x = MonoidAlgebra.single g (1 : k) • x :=
  rfl

/-- The algebra map of {name (full := Representation.ofModule')}`Representation.ofModule'` applied
to $`M` is the action of $`k[G]` on {lean}`M` that it was built from. -/
-- Both are the `k[G]`-linear extension of the same map on group elements, and `MonoidAlgebra.lift`
-- says that extension is unique.
theorem asAlgebraHom_ofModule' :
    (_root_.Representation.ofModule' (k := k) (G := G) M).asAlgebraHom = Algebra.lsmul k k M := by
  rw [_root_.Representation.asAlgebraHom_def, _root_.Representation.ofModule']
  exact (MonoidAlgebra.lift k (Module.End k M) G).apply_symm_apply _

@[simp]
theorem asAlgebraHom_ofModule'_apply (r : k[G]) (x : M) :
    (_root_.Representation.ofModule' (k := k) (G := G) M).asAlgebraHom r x = r • x := by
  rw [asAlgebraHom_ofModule']
  rfl

/-- *The $`k[G]`-module underlying
{name (full := Representation.ofModule')}`Representation.ofModule'` applied to $`M` is {lean}`M`
itself.* The map is the identity; the content is that the two $`k[G]`-actions agree. -/
noncomputable def ofModule'AsModuleEquiv :
    (_root_.Representation.ofModule' (k := k) (G := G) M).asModule ≃ₗ[k[G]] M where
  toFun := (_root_.Representation.ofModule' (k := k) (G := G) M).asModuleEquiv
  invFun := (_root_.Representation.ofModule' (k := k) (G := G) M).asModuleEquiv.symm
  map_add' := map_add _
  map_smul' r x := by
    rw [RingHom.id_apply, _root_.Representation.asModuleEquiv_map_smul,
      asAlgebraHom_ofModule'_apply]
  left_inv := (_root_.Representation.ofModule' (k := k) (G := G) M).asModuleEquiv.left_inv
  right_inv := (_root_.Representation.ofModule' (k := k) (G := G) M).asModuleEquiv.right_inv

/-- {name}`TauCeti.Representation.ofModule'AsModuleEquiv` is the identity map: its two sides are the
same type, and all it records is that their $`k[G]`-actions agree. -/
-- The proof is written `(rfl)` rather than `rfl`: the parenthesised form suppresses the automatic
-- `@[defeq]` tag, which an exported theorem may carry only if the definitions it unfolds are
-- exposed, and there is no reason to expose the body of the equivalence.
@[simp]
theorem ofModule'AsModuleEquiv_apply
    (x : (_root_.Representation.ofModule' (k := k) (G := G) M).asModule) :
    ofModule'AsModuleEquiv M x = x :=
  (rfl)

end Semiring

section Comp

variable {k G H : Type*} [CommSemiring k] [Monoid G] [Monoid H]
variable {M N : Type*} [AddCommMonoid M] [Module k M] [Module k[G] M] [IsScalarTower k k[G] M]
  [Module k[H] M] [AddCommMonoid N] [Module k N] [Module k[G] N] [IsScalarTower k k[G] N]
  [Module k[H] N]

/-- *Linear maps over a restricted group algebra are equivariant.* If $`k[H]` acts on {lean}`M` and
{lean}`N` through {lean}`f : H →* G`, then a $`k[H]`-linear map $`M \to N` commutes with the action
of {lean}`f h` in {name}`Representation.ofModule'`. -/
theorem map_ofModule'_comp (f : H →* G)
    (hM : ∀ (a : k[H]) (x : M), a • x = MonoidAlgebra.mapDomainRingHom k f a • x)
    (hN : ∀ (a : k[H]) (y : N), a • y = MonoidAlgebra.mapDomainRingHom k f a • y)
    (e : M →ₗ[k[H]] N) (h : H) (x : M) :
    e (_root_.Representation.ofModule' (k := k) (G := G) M (f h) x) =
      _root_.Representation.ofModule' (k := k) (G := G) N (f h) (e x) := by
  simp only [ofModule'_apply]
  have := e.map_smul (MonoidAlgebra.single h 1) x
  rwa [hM, hN, MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.mapDomain_single] at this

end Comp

section End

variable (k G : Type*) [CommSemiring k] [Monoid G]
variable (M : Type*) [AddCommMonoid M] [Module k[G] M]

/-- *The action of {lean}`G` on a $`k[G]`-module {lean}`M`, over the ring
$`\operatorname{End}_{k[G]}(M)`.* A group element $`g` acts by the basis element
{forward_lean}`MonoidAlgebra.single g 1`, which commutes with every $`k[G]`-linear endomorphism of
{lean}`M`. -/
noncomputable def ofModuleEnd : _root_.Representation (Module.End k[G] M) G M where
  toFun g :=
    { toFun v := MonoidAlgebra.single g (1 : k) • v
      map_add' := smul_add _
      map_smul' f v := (f.map_smul _ v).symm }
  map_one' := by
    ext v
    simp [← MonoidAlgebra.one_def]
  map_mul' g h := by
    ext v
    simp [smul_smul]

variable {k G M}

/-- A group element acts on {lean}`TauCeti.Representation.ofModuleEnd k G M` through the
corresponding group-algebra basis element. -/
@[simp]
theorem ofModuleEnd_apply (g : G) (v : M) :
    ofModuleEnd k G M g v = MonoidAlgebra.single g (1 : k) • v :=
  (rfl)

/-- *The subrepresentations of {lean}`ofModuleEnd k G M` are $`k[G]`-submodules.* A group element
acts by its basis element, and a scalar $`c` by {name}`MonoidAlgebra.single` applied to $`1` and
$`c`, which is central in $`k[G]` and so acts by an element of $`\operatorname{End}_{k[G]}(M)`. -/
theorem ofModuleEnd_smul_mem {W : Subrepresentation (ofModuleEnd k G M)} (x : k[G]) {v : M}
    (hv : v ∈ W) : x • v ∈ W := by
  rw [← Subrepresentation.mem_toSubmodule] at hv ⊢
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simpa [add_smul] using add_mem hx hy
  | single g c =>
    let f : Module.End k[G] M :=
      { toFun w := MonoidAlgebra.single (1 : G) c • w
        map_add' := smul_add _
        map_smul' y w := by simp only [RingHom.id_apply, smul_smul, MonoidAlgebra.single_one_comm] }
    have hf : MonoidAlgebra.single g c • v = f • ofModuleEnd k G M g v := by
      simp [f, Module.End.smul_def, smul_smul, MonoidAlgebra.single_mul_single]
    rw [hf]
    exact W.toSubmodule.smul_mem f (W.apply_mem_toSubmodule g hv)

end End

section EndSimple

variable {k G : Type*} [CommRing k] [Monoid G]
variable {M : Type*} [AddCommGroup M] [Module k[G] M]

/-- *The representation of {lean}`G` over $`\operatorname{End}_{k[G]}(M)` on a simple $`k[G]`-module
{lean}`M` is irreducible*, as its subrepresentations are $`k[G]`-submodules
({name}`TauCeti.Representation.ofModuleEnd_smul_mem`). -/
instance isSimpleOrder_subrepresentation_ofModuleEnd [IsSimpleModule k[G] M] :
    IsSimpleOrder (Subrepresentation (ofModuleEnd k G M)) where
  __ := have := IsSimpleModule.nontrivial k[G] M; Subrepresentation.instNontrivial
  eq_bot_or_eq_top W := by
    let N : Submodule k[G] M :=
      { carrier := W
        add_mem' := W.toSubmodule.add_mem
        zero_mem' := W.toSubmodule.zero_mem
        smul_mem' x _ hv := ofModuleEnd_smul_mem x hv }
    refine (IsSimpleOrder.eq_bot_or_eq_top N).imp (fun h ↦ ?_) (fun h ↦ ?_) <;>
      refine SetLike.ext fun v ↦ ?_
    · simpa [N] using SetLike.ext_iff.1 h v
    · simpa [N] using SetLike.ext_iff.1 h v

end EndSimple

section Field

variable {k G : Type*} [Field k] [Monoid G]
variable (M : Type*) [AddCommGroup M] [Module k M] [Module k[G] M] [IsScalarTower k k[G] M]

/-- *{name (full := Representation.ofModule')}`Representation.ofModule'` applied to $`M` is
irreducible exactly when {lean}`M` is a simple $`k[G]`-module.* This is the form of
{name}`Representation.irreducible_iff_isSimpleModule_asModule` that applies to a module given in
advance, with no type synonym in the way. -/
theorem isIrreducible_ofModule'_iff :
    (_root_.Representation.ofModule' (k := k) (G := G) M).IsIrreducible ↔
      IsSimpleModule k[G] M := by
  rw [_root_.Representation.irreducible_iff_isSimpleModule_asModule]
  exact (ofModule'AsModuleEquiv M).isSimpleModule_iff

end Field

section Character

variable {k G : Type*} [Field k] [Monoid G]

/-- *The character of {name}`Representation.ofModule'` of a finite product of $`k[G]`-modules is the
sum of the characters of the factors.* This is the finite-product counterpart of
{name (scope := "TauCeti.RepresentationTheory.FDRep.Basic")}`Representation.char_prod`, for
representations read off a $`k[G]`-module; a factor of the form
{name (full := Representation.asModule)}`asModule` of $`\rho` is then evaluated by
{forward}`Representation.char_ofModule'_asModule`. -/
-- A group element acts on the product coordinatewise: `(MonoidAlgebra.single g 1 • x) i` is
-- `MonoidAlgebra.single g 1 • x i`, by `ofModule'_apply` and `Pi.smul_apply`, both of which hold
-- by `rfl`.  Rewriting with them instead of `rfl` is measurably slower, so `rfl` is kept.
@[simp]
theorem char_ofModule'_pi {ι : Type*} [Fintype ι] (M : ι → Type*) [∀ i, AddCommGroup (M i)]
    [∀ i, Module k (M i)] [∀ i, Module k[G] (M i)] [∀ i, IsScalarTower k k[G] (M i)]
    [∀ i, FiniteDimensional k (M i)] (g : G) :
    (_root_.Representation.ofModule' (k := k) (G := G) ((i : ι) → M i)).character g =
      ∑ i, (_root_.Representation.ofModule' (k := k) (G := G) (M i)).character g :=
  LinearMap.trace_piMap fun i ↦ _root_.Representation.ofModule' (k := k) (G := G) (M i) g

/-- *The character of {lean}`_root_.Representation.ofModule' (k := k) (G := G) ρ.asModule` is the
character of {lean}`ρ`.* This lets a character computed on a $`k[G]`-module assembled from
{name (full := Representation.asModule)}`asModule` summands be expressed through the original
representations. -/
-- `ρ.asModuleEquiv` conjugates the action on `ρ.asModule` into `ρ g`, and the trace is invariant
-- under conjugation.  The conjugation identity is proved pointwise with explicit rewrites rather
-- than `simp`, which would leave a goal closed only by identifying `ρ.asModule` with `V`.
@[simp]
theorem _root_.Representation.char_ofModule'_asModule {V : Type*} [AddCommGroup V] [Module k V]
    (ρ : _root_.Representation k G V) (g : G) :
    (_root_.Representation.ofModule' (k := k) (G := G) ρ.asModule).character g = ρ.character g := by
  have h : _root_.Representation.ofModule' (k := k) (G := G) ρ.asModule g =
      ρ.asModuleEquiv.symm.conj (ρ g) := by
    ext x
    rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_symm,
      _root_.Representation.asModuleEquiv_symm_map_rho, LinearEquiv.symm_apply_apply,
      ofModule'_apply, MonoidAlgebra.of_apply]
  rw [_root_.Representation.character, h, LinearMap.trace_conj', _root_.Representation.character]

end Character

end Representation

end TauCeti
