/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.TensorProduct.Finite
public import Mathlib.RingTheory.TensorProduct.Free
public import Mathlib.Topology.Algebra.Module.ModuleTopology
import scripts.DocRoles

set_option doc.verso true

/-!
# Extension of scalars along a ring homomorphism

For a ring homomorphism $`f : A \to B` and an $`A`-module $`M`, the extension of scalars of $`M`
along $`f` is $`B \otimes_{A} M` for the $`A`-algebra structure {name}`RingHom.toAlgebra` of $`f` on
$`B`, written $`B \otimes_{A, f} M` in the docstrings. Installing {name}`RingHom.toAlgebra` of $`f`
as an instance is not possible in general: when $`B = A` and $`f` is not the identity it competes
with {name}`Algebra.id`, and on $`A \otimes_{A} M` the $`A`-module structure acting on the left
factor competes with the one acting through the base ring. The type synonym
{forward}`TauCeti.TensorAlong` applied to $`f` and $`M` keeps {name}`RingHom.toAlgebra` of $`f`
local and carries only the $`B`-module structure through the left factor, together with the
$`B`-module topology when $`B` is a topological semiring.

## Main definitions

* {forward}`TauCeti.TensorAlong` applied to $`f` and $`M`: the extension of scalars
  $`B \otimes_{A, f} M` as a $`B`-module.
* {forward}`TauCeti.TensorAlong.tmul`: the pure tensor $`b \otimes m`.
* {forward}`TauCeti.TensorAlong.basis`: the basis $`1 \otimes b i` extending a basis $`b` of $`M`.
* {forward}`TauCeti.TensorAlong.liftAddHom`: the lift of a biadditive map balanced along $`f`.
* {forward}`TauCeti.TensorAlong.algebraMapEquiv`: extension of scalars along {name}`algebraMap` from
  $`A` to $`B` is $`B \otimes_{A} M`.

## Main statements

* {forward}`TauCeti.TensorAlong.inductionOn`: induction over sums of pure tensors.
* {forward}`TauCeti.TensorAlong.ext`: $`B`-linear maps out of $`B \otimes_{A, f} M` agree once they
  agree on the tensors $`1 \otimes m`.
* {forward}`TauCeti.TensorAlong.addHom_ext`: additive maps out of $`B \otimes_{A, f} M` agree once
  they agree on pure tensors.
-/

public section

noncomputable section

open scoped TensorProduct

namespace TauCeti

variable {A B : Type*} [CommSemiring A] [CommSemiring B]

/-- *Extension of scalars along a ring homomorphism.* For {lean}`f : A →+* B` and an
{lean}`A`-module {lean}`M`, {lean}`TensorAlong f M` is $`B \otimes_{A} M` for the {lean}`A`-algebra
structure {lean}`f.toAlgebra` on {lean}`B`, a {lean}`B`-module through the left factor. The type
synonym keeps the {lean}`A`-algebra structure on {lean}`B` local, which matters when $`B = A` and
{lean}`f` is not the identity. It is {attr}`implicit_reducible`, like Mathlib's {name}`DirectSum`,
so that the additive group and monoid structures agree during instance search. -/
@[expose, implicit_reducible]
def TensorAlong (f : A →+* B) (M : Type*) [AddCommMonoid M] [Module A M] : Type _ :=
  letI := f.toAlgebra
  B ⊗[A] M

namespace TensorAlong

section Instances

variable (f : A →+* B) (M : Type*) [AddCommMonoid M] [Module A M]

instance instAddCommMonoid : AddCommMonoid (TensorAlong f M) :=
  letI := f.toAlgebra
  (inferInstance : AddCommMonoid (B ⊗[A] M))

instance instModule : Module B (TensorAlong f M) :=
  letI := f.toAlgebra
  (inferInstance : Module B (B ⊗[A] M))

instance instModuleFinite [Module.Finite A M] : Module.Finite B (TensorAlong f M) :=
  letI := f.toAlgebra
  (inferInstance : Module.Finite B (B ⊗[A] M))

instance instModuleFree [Module.Free A M] : Module.Free B (TensorAlong f M) :=
  letI := f.toAlgebra
  (inferInstance : Module.Free B (B ⊗[A] M))

/-- {lean}`TensorAlong f M` carries its {lean}`B`-module topology. -/
instance instTopologicalSpace [TopologicalSpace B] : TopologicalSpace (TensorAlong f M) :=
  moduleTopology B (TensorAlong f M)

instance instIsModuleTopology [TopologicalSpace B] : IsModuleTopology B (TensorAlong f M) :=
  ⟨rfl⟩

end Instances

instance instAddCommGroup {B : Type*} [CommRing B] (f : A →+* B) (M : Type*) [AddCommMonoid M]
    [Module A M] : AddCommGroup (TensorAlong f M) :=
  letI := f.toAlgebra
  (inferInstance : AddCommGroup (B ⊗[A] M))

variable {f : A →+* B} {M : Type*} [AddCommMonoid M] [Module A M]

/-- The pure tensor $`b \otimes m` in $`B \otimes_{A, f} M`. -/
def tmul (b : B) (m : M) : TensorAlong f M :=
  letI := f.toAlgebra
  b ⊗ₜ[A] m

/-- {lean}`(tmul b m : TensorAlong f M)` is the pure tensor {lean}`letI := f.toAlgebra; b ⊗ₜ[A] m`
of $`B \otimes_{A} M` for {lean}`f.toAlgebra`. -/
theorem tmul_def (b : B) (m : M) :
    (tmul b m : TensorAlong f M) = (letI := f.toAlgebra; (b ⊗ₜ[A] m : B ⊗[A] M)) :=
  (rfl)

@[simp]
theorem zero_tmul (m : M) : tmul (0 : B) m = (0 : TensorAlong f M) :=
  letI := f.toAlgebra
  TensorProduct.zero_tmul B m

@[simp]
theorem tmul_zero (b : B) : tmul b (0 : M) = (0 : TensorAlong f M) :=
  letI := f.toAlgebra
  TensorProduct.tmul_zero M b

theorem add_tmul (b b' : B) (m : M) :
    (tmul (b + b') m : TensorAlong f M) = tmul b m + tmul b' m :=
  letI := f.toAlgebra
  TensorProduct.add_tmul b b' m

theorem tmul_add (b : B) (m m' : M) :
    (tmul b (m + m') : TensorAlong f M) = tmul b m + tmul b m' :=
  letI := f.toAlgebra
  TensorProduct.tmul_add b m m'

/-- {lean}`B` acts on $`B \otimes_{A, f} M` through the left factor. -/
@[simp]
theorem smul_tmul' (b b' : B) (m : M) : b • (tmul b' m : TensorAlong f M) = tmul (b * b') m :=
  letI := f.toAlgebra
  TensorProduct.smul_tmul' b b' m

/-- Scalars of {lean}`A` move across the tensor sign through {lean}`f`. -/
theorem tmul_smul (b : B) (a : A) (m : M) :
    (tmul b (a • m) : TensorAlong f M) = tmul (f a * b) m :=
  letI := f.toAlgebra
  (TensorProduct.smul_tmul a b m).symm

/-- *Induction on $`B \otimes_{A, f} M`*: a property of pure tensors that is closed under sums holds
everywhere. -/
@[elab_as_elim]
theorem inductionOn {motive : TensorAlong f M → Prop} (x : TensorAlong f M)
    (tmul : ∀ (b : B) (m : M), motive (tmul b m))
    (add : ∀ x y, motive x → motive y → motive (x + y)) : motive x :=
  letI := f.toAlgebra
  TensorProduct.inductionOn (motive := motive) x tmul add

/-- {lean}`B`-linear maps out of $`B \otimes_{A, f} M` agree once they agree on the tensors
$`1 \otimes m`. -/
@[ext]
theorem ext {N : Type*} [AddCommMonoid N] [Module B N] {φ ψ : TensorAlong f M →ₗ[B] N}
    (h : ∀ m : M, φ (tmul 1 m) = ψ (tmul 1 m)) : φ = ψ := by
  refine LinearMap.ext fun x => inductionOn x (fun b m => ?_) fun x y hx hy => by
    rw [map_add, map_add, hx, hy]
  rw [← mul_one b, ← smul_tmul', map_smul, map_smul, h]

variable (f) in
/-- The basis $`1 \otimes b i` of $`B \otimes_{A, f} M` extending a basis {lean}`b` of {lean}`M`. -/
def basis {ι : Type*} (b : Module.Basis ι A M) : Module.Basis ι B (TensorAlong f M) :=
  letI := f.toAlgebra
  Algebra.TensorProduct.basis B b

/-- {lean}`basis f b` is Mathlib's base-changed basis
{lean}`letI := f.toAlgebra; Algebra.TensorProduct.basis B b` for {lean}`f.toAlgebra`. -/
theorem basis_def {ι : Type*} (b : Module.Basis ι A M) :
    basis f b = (letI := f.toAlgebra; Algebra.TensorProduct.basis B b) :=
  (rfl)

@[simp]
theorem basis_apply {ι : Type*} (b : Module.Basis ι A M) (i : ι) :
    basis f b i = tmul 1 (b i) :=
  letI := f.toAlgebra
  Algebra.TensorProduct.basis_apply b i

/-- The coordinates of $`c \otimes m` in the base-changed basis are {lean}`c` times the images under
{lean}`f` of the coordinates of {lean}`m`. -/
@[simp]
theorem basis_repr_tmul {ι : Type*} (b : Module.Basis ι A M) (c : B) (m : M) :
    (basis f b).repr (tmul c m) = c • Finsupp.mapRange f (map_zero f) (b.repr m) :=
  letI := f.toAlgebra
  Algebra.TensorProduct.basis_repr_tmul b c m

section Lift

variable (f M) in
/-- The biadditive map $`(b, m) \mapsto b \otimes m` into $`B \otimes_{A, f} M`: Mathlib's
{name}`TensorProduct.mk` for {lean}`f.toAlgebra`, as an additive map. -/
def mkAddHom : B →+ M →+ TensorAlong f M :=
  letI := f.toAlgebra
  (LinearMap.toAddMonoidHom'.comp (TensorProduct.mk A B M).toAddMonoidHom :
    B →+ M →+ B ⊗[A] M)

@[simp]
theorem mkAddHom_apply (b : B) (m : M) : mkAddHom f M b m = tmul b m :=
  (rfl)

variable {P : Type*} [AddCommMonoid P]

variable (f) in
/-- *The universal property of $`B \otimes_{A, f} M` for additive maps*: a biadditive map {lean}`φ`
that is balanced along {lean}`f`, $`\varphi(f(a) \cdot b, m) = \varphi(b, a \cdot m)`, lifts to
$`B \otimes_{A, f} M`. This is {name}`TensorProduct.liftAddHom` for {lean}`f.toAlgebra`. -/
def liftAddHom (φ : B →+ M →+ P) (hφ : ∀ (a : A) (b : B) (m : M), φ (f a * b) m = φ b (a • m)) :
    TensorAlong f M →+ P :=
  letI := f.toAlgebra
  TensorProduct.liftAddHom φ fun a b m => by rw [Algebra.smul_def]; exact hφ a b m

@[simp]
theorem liftAddHom_tmul (φ : B →+ M →+ P)
    (hφ : ∀ (a : A) (b : B) (m : M), φ (f a * b) m = φ b (a • m)) (b : B) (m : M) :
    liftAddHom f φ hφ (tmul b m) = φ b m :=
  letI := f.toAlgebra
  TensorProduct.liftAddHom_tmul _ _ b m

/-- Additive maps out of $`B \otimes_{A, f} M` agree once they agree on pure tensors: the uniqueness
half of the universal property {name}`liftAddHom`. -/
@[ext]
theorem addHom_ext {φ ψ : TensorAlong f M →+ P}
    (h : ∀ (b : B) (m : M), φ (tmul b m) = ψ (tmul b m)) : φ = ψ :=
  AddMonoidHom.ext fun x => inductionOn x h fun x y hx hy => by rw [map_add, map_add, hx, hy]

end Lift

section AlgebraMap

variable [Algebra A B]

/-- The map $`B \otimes_{A} M \to B \otimes_{A, \operatorname{algebraMap}(A, B)} M` that is the
identity on pure tensors. -/
private def toAlgebraMap : B ⊗[A] M →+ TensorAlong (algebraMap A B) M :=
  TensorProduct.liftAddHom (mkAddHom (algebraMap A B) M) fun a b m => by
    rw [mkAddHom_apply, mkAddHom_apply, tmul_smul, Algebra.smul_def]

/-- The map $`B \otimes_{A, \operatorname{algebraMap}(A, B)} M \to B \otimes_{A} M` that is the
identity on pure tensors. -/
private def ofAlgebraMap : TensorAlong (algebraMap A B) M →+ B ⊗[A] M :=
  liftAddHom (algebraMap A B)
    (LinearMap.toAddMonoidHom'.comp (TensorProduct.mk A B M).toAddMonoidHom) fun a b m => by
      simp only [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom'_apply,
        LinearMap.toAddMonoidHom_coe, TensorProduct.mk_apply, ← Algebra.smul_def,
        TensorProduct.smul_tmul]

private theorem toAlgebraMap_tmul (b : B) (m : M) :
    toAlgebraMap (b ⊗ₜ[A] m) = (tmul b m : TensorAlong (algebraMap A B) M) :=
  TensorProduct.liftAddHom_tmul _ _ b m

private theorem ofAlgebraMap_tmul (b : B) (m : M) :
    ofAlgebraMap (tmul b m : TensorAlong (algebraMap A B) M) = b ⊗ₜ[A] m :=
  liftAddHom_tmul _ _ b m

variable (A B M) in
/-- *Extension of scalars along {lean}`algebraMap A B` is $`B \otimes_{A} M`*: the {lean}`B`-linear
equivalence $`B \otimes_{A} M \simeq B \otimes_{A, \operatorname{algebraMap}(A, B)} M` that is the
identity on pure tensors. It is not the identity map, because the {lean}`A`-module structure on
{lean}`B` from {lean}`(algebraMap A B).toAlgebra` agrees with the given one only propositionally. -/
def algebraMapEquiv : B ⊗[A] M ≃ₗ[B] TensorAlong (algebraMap A B) M :=
  AddEquiv.toLinearEquiv
    { toFun := toAlgebraMap
      invFun := ofAlgebraMap
      left_inv x := by
        induction x using TensorProduct.inductionOn with
        | tmul b m => rw [toAlgebraMap_tmul, ofAlgebraMap_tmul]
        | add x y hx hy => rw [map_add, map_add, hx, hy]
      right_inv x := by
        induction x using inductionOn with
        | tmul b m => rw [ofAlgebraMap_tmul, toAlgebraMap_tmul]
        | add x y hx hy => rw [map_add, map_add, hx, hy]
      map_add' := map_add _ }
    fun c x => by
      induction x using TensorProduct.inductionOn with
      | tmul b m =>
        simp only [AddEquiv.coe_mk, Equiv.coe_fn_mk, TensorProduct.smul_tmul', toAlgebraMap_tmul,
          smul_tmul', smul_eq_mul]
      | add x y hx hy => rw [smul_add, map_add, map_add, hx, hy, smul_add]

@[simp]
theorem algebraMapEquiv_tmul (b : B) (m : M) :
    algebraMapEquiv A B M (b ⊗ₜ[A] m) = tmul b m :=
  toAlgebraMap_tmul b m

@[simp]
theorem algebraMapEquiv_symm_tmul (b : B) (m : M) :
    (algebraMapEquiv A B M).symm (tmul b m) = b ⊗ₜ[A] m :=
  ofAlgebraMap_tmul b m

end AlgebraMap

end TensorAlong

end TauCeti
