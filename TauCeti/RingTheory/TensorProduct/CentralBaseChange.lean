/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.Algebra.Module.Submodule.Invariant
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import Mathlib.RingTheory.IsTensorProduct
public import Mathlib.RingTheory.TensorProduct.Maps
public import TauCeti.Algebra.TensorProduct.BaseChange
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.LinearAlgebra.TensorProduct.Prod
import Mathlib.RingTheory.Flat.IsBaseChange
import Mathlib.RingTheory.TensorProduct.IsBaseChangePi
import TauCeti.Algebra.Algebra.Tower
import TauCeti.LinearAlgebra.Exact
import TauCeti.RingTheory.Flat.IsBaseChange
import TauCeti.RingTheory.TensorProduct.Maps
import scripts.DocRoles

set_option doc.verso true

/-!
# Central base change of modules over an algebra

Let $`A` be a commutative ring, $`\Lambda` an $`A`-algebra (possibly noncommutative, so $`A` acts
centrally), and $`S` a commutative $`A`-algebra. For a left $`\Lambda`-module $`M` whose $`A`-module
structure is the restriction of its $`\Lambda`-module structure, the $`S`-module $`S \otimes_{A} M`
is a module over the ring $`S \otimes_{A} \Lambda`, with
$`(s \otimes l) \cdot (s' \otimes m) = (s \cdot s') \otimes (l \cdot m)`.

The main result is that, when $`S` is flat over $`A` and $`M` is finitely presented over $`\Lambda`,
the canonical $`S`-linear map
$`S \otimes_{A} \operatorname{Hom}_{\Lambda}(M, N) \to \operatorname{Hom}_{S \otimes_{A} \Lambda}(S \otimes_{A} M, S \otimes_{A} N)`,
$`s \otimes \varphi \mapsto s \cdot (1 \otimes \varphi)`, is an isomorphism for every
$`\Lambda`-module $`N`. As a consequence, projectivity of $`S \otimes_{A} M` over
$`S \otimes_{A} \Lambda` descends to $`M`, both along a single faithfully flat $`S`, and along a
family of flat $`A`-algebras that jointly detects the vanishing of finitely generated $`A`-modules.
Such families, for instance the completions of a Dedekind domain at its primes, are how lattices
over orders are compared with their local completions.

Faithfulness of the action also survives flat base change when $`M` is finitely generated over $`A`,
as a consequence of the injectivity of
$`S \otimes_{A} \operatorname{End}_A(M) \to \operatorname{End}_S(S \otimes_{A} M)`
({name}`LinearMap.tensorProduct_injective`).

The $`S \otimes_{A} \Lambda`-module structure on $`S \otimes_{A} M` is the definition
{forward}`TauCeti.CentralBaseChange.module`, which is not an instance: for $`M = \Lambda` it agrees
with the multiplication of $`S \otimes_{A} \Lambda` only propositionally. Files that use it activate
it with {lit}`attribute [local instance low]`, so that the multiplication of
$`S \otimes_{A} \Lambda` on itself is still found first. Mathlib's
{name}`TensorProduct.Algebra.module` builds the same kind of action from commuting $`S`- and
$`\Lambda`-actions, but $`S \otimes_{A} M` carries no $`\Lambda`-action instance, so the two
actions are packaged together here as an $`S`-algebra map
{forward}`TauCeti.CentralBaseChange.lsmul` into $`\operatorname{End}_{S}(S \otimes_{A} M)`. The
action and {forward}`TauCeti.CentralBaseChange.includeRight` need only commutative semirings $`A`
and $`S`, a semiring $`\Lambda`, and an additive monoid $`M`.

For a right $`\Lambda`-module, {forward}`TauCeti.CentralBaseChange.rightModule` extends the action
to $`(S \otimes_{A} \Lambda)^{mop}` using the compatibility of scalar extension with opposite
algebras. Use {lit}`open scoped TauCeti.CentralBaseChange` for this right action, its $`S`-scalar
tower, and commutation with the extended left action when $`M` is a bimodule.

## Main definitions

* {forward}`TauCeti.CentralBaseChange.lsmul`: the action of $`S \otimes_{A} \Lambda` on
  $`S \otimes_{A} M`, as an $`S`-algebra map.
* {forward}`TauCeti.CentralBaseChange.module`: the resulting $`S \otimes_{A} \Lambda`-module
  structure on $`S \otimes_{A} M`.
* {forward}`TauCeti.CentralBaseChange.includeRight`: the map $`m \mapsto 1 \otimes m`, semilinear
  along $`\Lambda \to S \otimes_{A} \Lambda`.
* {forward}`TauCeti.CentralBaseChange.map`: the $`S \otimes_{A} \Lambda`-linear map
  $`S \otimes_{A} M \to S \otimes_{A} N` induced by a $`\Lambda`-linear map $`M \to N`, and
  {forward}`TauCeti.CentralBaseChange.mapHom`, the same as an $`A`-linear map of
  $`\operatorname{Hom}` modules.
* {forward}`TauCeti.CentralBaseChange.congr`: the $`S \otimes_{A} \Lambda`-linear equivalence
  induced by a $`\Lambda`-linear equivalence, and {forward}`TauCeti.CentralBaseChange.prodRight` and
  {forward}`TauCeti.CentralBaseChange.piRight`, the compatibilities with binary products and with
  finite powers of $`\Lambda`.
* {forward}`TauCeti.CentralBaseChange.freeHomEquiv`: an $`S \otimes_{A} \Lambda`-linear map out of
  $`S \otimes_{A} (\iota \to \Lambda)` is the same as a family of values on the basis vectors
  $`1 \otimes \operatorname{single}_{i}(1)`.
* {forward}`TauCeti.CentralBaseChange.homEquiv`: for flat $`S` and finitely presented $`M`, the
  $`S`-linear equivalence
  $`S \otimes_{A} \operatorname{Hom}_{\Lambda}(M, N) \simeq_{S} \operatorname{Hom}_{S \otimes_{A} \Lambda}(S \otimes_{A} M, S \otimes_{A} N)`.

## Main results

* The {name}`Module.Free` instance for $`S \otimes_{A} (\iota \to \Lambda)` over
  $`S \otimes_{A} \Lambda`, for finite $`\iota`: the base change of a finite free
  $`\Lambda`-module is free.
* {forward}`TauCeti.CentralBaseChange.isBaseChange_mapHom`: for flat $`S` and finitely presented
  $`M`, {forward (full := TauCeti.CentralBaseChange.mapHom)}`mapHom` exhibits the
  $`\operatorname{Hom}` module over $`S \otimes_{A} \Lambda` as the base change of the
  $`\operatorname{Hom}` module over $`\Lambda`.
* {forward}`TauCeti.CentralBaseChange.projective_of_faithfullyFlat`: projectivity descends along a
  faithfully flat $`S`.
* {forward}`TauCeti.CentralBaseChange.projective_of_forall_projective`: projectivity descends along
  a family of flat $`A`-algebras that jointly detects the vanishing of finitely generated
  $`A`-modules, when $`A` is noetherian and $`M` is finite over $`A`.
* {forward}`TauCeti.CentralBaseChange.projective_of_forall_projective_of_forall_subsingleton`: the
  same along a family that jointly detects the vanishing of all $`A`-modules, with no finiteness
  over $`A`.
* {forward}`TauCeti.CentralBaseChange.lsmul_injective` and the corresponding {name}`FaithfulSMul`
  instance: for flat $`S`, if $`\Lambda` acts faithfully on $`M` and $`M` is finitely generated over
  $`A`, then $`S \otimes_{A} \Lambda` acts faithfully on $`S \otimes_{A} M`. For an algebra of
  operators on a finite free module over a domain, this makes the extended operator algebra act
  faithfully over the fraction field, so that its characters can be realized on eigenvectors there.

## Implementation notes

For $`M = \Lambda^n` the comparison is the base change $`N^n \to (S \otimes_{A} N)^n`. For general
$`M` one chooses a finite presentation $`\Lambda^m \to \Lambda^n \to M \to 0`; then
$`\operatorname{Hom}_{\Lambda}(M, N)` is the kernel of
$`\operatorname{Hom}_{\Lambda}(\Lambda^n, N) \to \operatorname{Hom}_{\Lambda}(\Lambda^m, N)`, and
flatness of $`S` preserves this kernel. This is the argument of Mathlib's
{name}`Module.FinitePresentation.isBaseChange_map`, the case $`\Lambda = A`, which the proof of
{forward (full := TauCeti.CentralBaseChange.isBaseChange_mapHom)}`isBaseChange_mapHom` follows. No
localization theory of the noncommutative ring $`\Lambda` is used.

## References

* C. A. Weibel, _The K-book_, Chapter I, §2, Locally free modules 2.4 and its proof, pp. 10–11.
* P. Deligne and J.-P. Serre, _Formes modulaires de poids 1_, Ann. Sci. ENS 7 (1974),
  Lemme 6.11 and its proof, for the faithfulness of an operator algebra over the fraction field.
-/

public section

open scoped TensorProduct

namespace TauCeti.CentralBaseChange

section Semiring

variable (A : Type*) [CommSemiring A] (S : Type*) [CommSemiring S] [Algebra A S]
  (Λ : Type*) [Semiring Λ] [Algebra A Λ]
  (M : Type*) [AddCommMonoid M] [Module A M] [Module Λ M] [IsScalarTower A Λ M]

/-- The action of $`S \otimes_{A} \Lambda` on $`S \otimes_{A} M`, as an {lean}`S`-algebra map to the
{lean}`S`-linear endomorphisms: $`s \otimes l` acts as $`s` on the left factor and as $`l` on the
right factor. -/
noncomputable def lsmul : S ⊗[A] Λ →ₐ[S] Module.End S (S ⊗[A] M) :=
  Algebra.TensorProduct.lift (Algebra.ofId S _)
    ((Module.End.baseChangeHom A S M).comp (Algebra.lsmul A A M))
    fun s _ ↦ by simpa only [Algebra.ofId_apply] using Algebra.commute_algebraMap_left s _

/-- The $`S \otimes_{A} \Lambda`-module structure on $`S \otimes_{A} M` given by
{name}`TauCeti.CentralBaseChange.lsmul`, with
$`(s \otimes l) \cdot (s' \otimes m) = (s \cdot s') \otimes (l \cdot m)`. It is not an instance,
since for $`M = \Lambda` it is only propositionally equal to the multiplication of
$`S \otimes_{A} \Lambda`; activate it with {lit}`attribute [local instance low]`. -/
noncomputable abbrev module : Module (S ⊗[A] Λ) (S ⊗[A] M) :=
  Module.compHom _ (lsmul A S Λ M).toRingHom

attribute [local instance low] module

variable {A S Λ M}

theorem smul_def (t : S ⊗[A] Λ) (x : S ⊗[A] M) : t • x = lsmul A S Λ M t x := (rfl)

theorem lsmul_tmul (s : S) (l : Λ) :
    lsmul A S Λ M (s ⊗ₜ[A] l) = s • (Algebra.lsmul A A M l).baseChange S := by
  rw [lsmul, Algebra.TensorProduct.lift_tmul, Algebra.ofId_apply, Algebra.algebraMap_eq_smul_one,
    smul_mul_assoc, one_mul, AlgHom.comp_apply]
  -- `Module.End.baseChangeHom` is `LinearMap.baseChange` bundled as an algebra map.
  rfl

@[simp]
theorem tmul_smul_tmul (s s' : S) (l : Λ) (m : M) :
    (s ⊗ₜ[A] l) • (s' ⊗ₜ[A] m) = (s * s') ⊗ₜ[A] (l • m) := by
  simp [smul_def, lsmul_tmul, TensorProduct.smul_tmul']

/-- The {lean}`S`-action on $`S \otimes_{A} M` is the action of $`S \otimes_{A} \Lambda` through
$`s \mapsto s \otimes 1`. -/
instance : IsScalarTower S (S ⊗[A] Λ) (S ⊗[A] M) where
  smul_assoc s t x := by simp only [smul_def, map_smul, LinearMap.smul_apply]

variable (Λ) in
/-- An {lean}`S`-submodule comes from an $`S \otimes_{A} \Lambda`-submodule iff it is stable under
every endomorphism obtained by extending multiplication by an element of {lean}`Λ`. -/
theorem exists_restrictScalars_eq_iff (N : Submodule S (S ⊗[A] M)) :
    (∃ W : Submodule (S ⊗[A] Λ) (S ⊗[A] M), W.restrictScalars S = N) ↔
      ∀ e : Λ, N ∈ Module.End.invtSubmodule ((Algebra.lsmul A A M e).baseChange S) := by
  simp only [Module.End.mem_invtSubmodule_iff_forall_mem_of_mem]
  constructor
  · rintro ⟨W, rfl⟩ e x hx
    rw [Submodule.restrictScalars_mem] at hx ⊢
    simpa [smul_def, lsmul_tmul] using W.smul_mem ((1 : S) ⊗ₜ[A] e) hx
  · intro h
    refine ⟨{ N.toAddSubmonoid with smul_mem' := ?_ }, rfl⟩
    intro t x hx
    induction t using TensorProduct.inductionOn with
    | add t u ht hu =>
      rw [add_smul]
      exact N.add_mem ht hu
    | tmul a e =>
      rw [smul_def, lsmul_tmul]
      exact N.smul_mem a (h e x hx)

/-- {lean}`S` acts centrally, so $`S \otimes_{A} \Lambda`-linear maps between such modules form an
{lean}`S`-module. -/
instance : SMulCommClass (S ⊗[A] Λ) S (S ⊗[A] M) where
  smul_comm t s x := by simp only [smul_def, LinearMap.map_smul]

/-- {lean}`A` acts centrally, so $`S \otimes_{A} \Lambda`-linear maps between such modules form an
{lean}`A`-module. -/
instance : SMulCommClass (S ⊗[A] Λ) A (S ⊗[A] M) where
  smul_comm t a x := by rw [← algebraMap_smul S a x, smul_comm, algebraMap_smul]

variable (A S Λ M) in
/-- The map $`m \mapsto 1 \otimes m`, semilinear along the canonical algebra map
$`\Lambda \to S \otimes_{A} \Lambda`, $`l \mapsto 1 \otimes l`. -/
noncomputable def includeRight :
    M →ₛₗ[RingHomClass.toRingHom (Algebra.TensorProduct.includeRight : Λ →ₐ[A] S ⊗[A] Λ)]
      S ⊗[A] M where
  toFun m := 1 ⊗ₜ[A] m
  map_add' := TensorProduct.tmul_add _
  map_smul' l m := by simp

@[simp]
theorem includeRight_apply (m : M) : includeRight A S Λ M m = (1 : S) ⊗ₜ[A] m := (rfl)

end Semiring

section RightAction

open MulOpposite

variable (A : Type*) [CommSemiring A] (S : Type*) [CommSemiring S] [Algebra A S]
  (Λ : Type*) [Semiring Λ] [Algebra A Λ]
  (M : Type*) [AddCommMonoid M] [Module A M] [Module Λᵐᵒᵖ M] [IsScalarTower A Λᵐᵒᵖ M]

attribute [local instance low] module

/-- The right action on $`S \otimes_{A} M` obtained by extending the $`\Lambda^{mop}`-action on
{lean}`M`. -/
noncomputable scoped instance rightModule : Module (S ⊗[A] Λ)ᵐᵒᵖ (S ⊗[A] M) :=
  Module.compHom _ (Algebra.TensorProduct.baseChangeOpAlgEquiv A S Λ).symm.toRingHom

variable {A S Λ M} in
/-- The extended right action on pure tensors multiplies the {lean}`S` coefficients and acts on
{lean}`M`. -/
@[simp]
theorem op_tmul_smul_tmul (a b : S) (l : Λ) (m : M) :
    op (a ⊗ₜ[A] l) • (b ⊗ₜ[A] m) = (a * b) ⊗ₜ[A] (op l • m) := by
  let e := (Algebra.TensorProduct.baseChangeOpAlgEquiv A S Λ).symm
  calc
    _ = e (op (a ⊗ₜ[A] l)) • (b ⊗ₜ[A] m) :=
      MulAction.compHom_smul_def e.toRingHom.toMonoidHom _ _
    _ = _ := by simp only [e, Algebra.TensorProduct.baseChangeOpAlgEquiv_symm_tmul, tmul_smul_tmul]

/-- The extended right action restricts to the scalar action of {lean}`S`. -/
scoped instance rightTower : IsScalarTower S (S ⊗[A] Λ)ᵐᵒᵖ (S ⊗[A] M) :=
  (Algebra.TensorProduct.baseChangeOpAlgEquiv A S Λ).symm.toAlgHom.isScalarTower_compHom
    (M := S ⊗[A] M)

variable [Module Λ M] [IsScalarTower A Λ M] [SMulCommClass Λ Λᵐᵒᵖ M]

/-- Commuting left and right actions on {lean}`M` extend to commuting actions on $`S \otimes_{A} M`.
-/
scoped instance actionComm : SMulCommClass (S ⊗[A] Λ) (S ⊗[A] Λ)ᵐᵒᵖ (S ⊗[A] M) where
  smul_comm l r x := by
    obtain ⟨r, rfl⟩ := op_surjective r
    induction l using TensorProduct.inductionOn with
    | add l l' hl hl' => simp only [add_smul, smul_add, hl, hl']
    | tmul a l =>
      induction r using TensorProduct.inductionOn with
      | add r r' hr hr' => simp only [op_add, add_smul, smul_add, hr, hr']
      | tmul b r =>
        induction x using TensorProduct.inductionOn with
        | add x x' hx hx' => simp only [smul_add, hx, hx']
        | tmul c m => simp [mul_left_comm, smul_comm l (op r)]

end RightAction

variable {A : Type*} [CommRing A] {S : Type*} [CommRing S] [Algebra A S]
  {Λ : Type*} [Ring Λ] [Algebra A Λ]
  {M : Type*} [AddCommGroup M] [Module A M] [Module Λ M] [IsScalarTower A Λ M]

attribute [local instance low] module

/-- An $`S \otimes_{A} \Lambda`-linear map out of $`S \otimes_{A} M` is determined by its values on
the tensors $`1 \otimes m`. -/
@[ext]
theorem hom_ext {P : Type*} [AddCommGroup P] [Module (S ⊗[A] Λ) P]
    {f g : S ⊗[A] M →ₗ[S ⊗[A] Λ] P} (h : ∀ m, f ((1 : S) ⊗ₜ m) = g ((1 : S) ⊗ₜ m)) : f = g := by
  ext x
  induction x using TensorProduct.inductionOn with
  | tmul s m =>
    have hs : s ⊗ₜ[A] m = (s ⊗ₜ[A] (1 : Λ)) • ((1 : S) ⊗ₜ[A] m) := by simp
    rw [hs, map_smul, map_smul, h]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

variable {N : Type*} [AddCommGroup N] [Module A N] [Module Λ N] [IsScalarTower A Λ N]
  {P : Type*} [AddCommGroup P] [Module A P] [Module Λ P] [IsScalarTower A Λ P]

variable (S) in
/-- The $`S \otimes_{A} \Lambda`-linear map $`S \otimes_{A} M \to S \otimes_{A} N`,
$`s \otimes m \mapsto s \otimes \varphi m`, induced by a {lean}`Λ`-linear map $`\varphi : M \to N`.
Its underlying function is {name}`LinearMap.lTensor` ({forward}`coe_map`). -/
noncomputable def map (φ : M →ₗ[Λ] N) : S ⊗[A] M →ₗ[S ⊗[A] Λ] S ⊗[A] N where
  toFun := (φ.restrictScalars A).lTensor S
  map_add' := map_add _
  map_smul' t x := by
    induction t using TensorProduct.inductionOn with
    | tmul s l =>
      induction x using TensorProduct.inductionOn with
      | tmul s' m => simp
      | add x y hx hy => simp only [smul_add, map_add, hx, hy]
    | add t t' ht ht' => simp only [add_smul, map_add, ht, ht']

theorem coe_map (φ : M →ₗ[Λ] N) :
    ⇑(map S φ : S ⊗[A] M →ₗ[S ⊗[A] Λ] S ⊗[A] N) = (φ.restrictScalars A).lTensor S := (rfl)

@[simp]
theorem map_tmul (φ : M →ₗ[Λ] N) (s : S) (m : M) : map S φ (s ⊗ₜ[A] m) = s ⊗ₜ φ m := (rfl)

@[simp]
theorem map_id :
    map S (LinearMap.id : M →ₗ[Λ] M) = (LinearMap.id : S ⊗[A] M →ₗ[S ⊗[A] Λ] S ⊗[A] M) := by
  ext; simp

theorem map_comp (ψ : N →ₗ[Λ] P) (φ : M →ₗ[Λ] N) :
    map S (ψ ∘ₗ φ) = (map S ψ ∘ₗ map S φ : S ⊗[A] M →ₗ[S ⊗[A] Λ] S ⊗[A] P) := by
  ext; simp

variable (S) in
/-- {name}`map` preserves surjectivity, since $`S \otimes_{A} -` is right exact. -/
theorem map_surjective {φ : M →ₗ[Λ] N} (hφ : Function.Surjective φ) :
    Function.Surjective (map S φ : S ⊗[A] M →ₗ[S ⊗[A] Λ] S ⊗[A] N) := by
  rw [coe_map]
  exact LinearMap.lTensor_surjective S hφ

variable (S) in
/-- The $`S \otimes_{A} \Lambda`-linear equivalence $`S \otimes_{A} M \simeq S \otimes_{A} N`,
$`s \otimes m \mapsto s \otimes \varphi m`, induced by a {lean}`Λ`-linear equivalence
$`\varphi : M \simeq N`. -/
noncomputable def congr (φ : M ≃ₗ[Λ] N) : S ⊗[A] M ≃ₗ[S ⊗[A] Λ] S ⊗[A] N :=
  .ofLinearMap (map S φ.toLinearMap) (map S φ.symm.toLinearMap)
    (by rw [← map_comp, φ.comp_symm, map_id]) (by rw [← map_comp, φ.symm_comp, map_id])

@[simp]
theorem congr_tmul (φ : M ≃ₗ[Λ] N) (s : S) (m : M) : congr S φ (s ⊗ₜ[A] m) = s ⊗ₜ φ m := (rfl)

@[simp]
theorem congr_symm_tmul (φ : M ≃ₗ[Λ] N) (s : S) (n : N) :
    (congr S φ).symm (s ⊗ₜ[A] n) = s ⊗ₜ φ.symm n := (rfl)

/-- {name}`TensorProduct.prodRight` is $`S \otimes_{A} \Lambda`-linear. -/
private theorem prodRight_smul (t : S ⊗[A] Λ) (x : S ⊗[A] (M × N)) :
    TensorProduct.prodRight A S S M N (t • x) = t • TensorProduct.prodRight A S S M N x := by
  induction t using TensorProduct.inductionOn with
  | tmul s l =>
    induction x using TensorProduct.inductionOn with
    | tmul s' m => simp
    | add x y hx hy => simp only [smul_add, map_add, hx, hy]
  | add t t' ht ht' => simp only [add_smul, map_add, ht, ht']

variable (A S Λ M N) in
/-- Central base change commutes with binary products: the $`S \otimes_{A} \Lambda`-linear
equivalence $`S \otimes_{A} (M \times N) \simeq (S \otimes_{A} M) \times (S \otimes_{A} N)` of
{name}`TensorProduct.prodRight`. -/
noncomputable def prodRight : S ⊗[A] (M × N) ≃ₗ[S ⊗[A] Λ] (S ⊗[A] M) × (S ⊗[A] N) where
  __ := TensorProduct.prodRight A S S M N
  map_smul' := prodRight_smul

@[simp]
theorem prodRight_tmul (s : S) (x : M × N) :
    prodRight A S Λ M N (s ⊗ₜ[A] x) = (s ⊗ₜ x.1, s ⊗ₜ x.2) := (rfl)

@[simp]
theorem prodRight_symm_tmul (s : S) (m : M) (n : N) :
    (prodRight A S Λ M N).symm (s ⊗ₜ[A] m, s ⊗ₜ[A] n) = s ⊗ₜ (m, n) := by
  rw [LinearEquiv.symm_apply_eq, prodRight_tmul]

variable (A S Λ M N) in
/-- {name}`TauCeti.CentralBaseChange.map` as an {lean}`A`-linear map
$`\operatorname{Hom}_{\Lambda}(M, N) \to \operatorname{Hom}_{S \otimes_{A} \Lambda}(S \otimes_{A} M, S \otimes_{A} N)`.
For flat {lean}`S` and finitely presented {lean}`M` it exhibits its target as the base change of its
source ({forward}`isBaseChange_mapHom`). -/
noncomputable def mapHom : (M →ₗ[Λ] N) →ₗ[A] S ⊗[A] M →ₗ[S ⊗[A] Λ] S ⊗[A] N where
  toFun := map S
  map_add' φ ψ := by ext; simp [TensorProduct.tmul_add]
  map_smul' a φ := by ext; simp [TensorProduct.tmul_smul]

@[simp]
theorem mapHom_apply (φ : M →ₗ[Λ] N) : mapHom A S Λ M N φ = map S φ := (rfl)

section Free

/-! ### The comparison for finite free modules -/

variable {ι : Type*}

/-- The coordinates of $`S \otimes_{A} (\iota \to \Lambda)` in $`S \otimes_{A} \Lambda` are
$`S \otimes_{A} \Lambda`-linear. -/
private theorem piRightHom_smul (t : S ⊗[A] Λ) (x : S ⊗[A] (ι → Λ)) (i : ι) :
    TensorProduct.piRightHom A S S (fun _ : ι ↦ Λ) (t • x) i =
      t * TensorProduct.piRightHom A S S (fun _ : ι ↦ Λ) x i := by
  induction t using TensorProduct.inductionOn with
  | tmul s l =>
    induction x using TensorProduct.inductionOn with
    | tmul s' v => simp
    | add x y hx hy => simp only [smul_add, map_add, Pi.add_apply, hx, hy, mul_add]
  | add t t' ht ht' => simp only [add_smul, map_add, Pi.add_apply, ht, ht', add_mul]

variable [Fintype ι] [DecidableEq ι]

/-- Every element of $`S \otimes_{A} (\iota \to \Lambda)` is the combination of the basis vectors
$`1 \otimes \operatorname{single}_{i}(1)` with its coordinates in $`S \otimes_{A} \Lambda`. -/
private theorem sum_piRightHom_smul (x : S ⊗[A] (ι → Λ)) :
    ∑ i, TensorProduct.piRightHom A S S (fun _ : ι ↦ Λ) x i •
      ((1 : S) ⊗ₜ[A] (Pi.single i 1 : ι → Λ)) = x := by
  induction x using TensorProduct.inductionOn with
  | tmul s v =>
    simp only [TensorProduct.piRightHom_tmul, tmul_smul_tmul, mul_one, ← Pi.single_smul',
      smul_eq_mul, ← TensorProduct.tmul_sum, Finset.univ_sum_single]
  | add x y hx hy => simp only [map_add, Pi.add_apply, add_smul, Finset.sum_add_distrib, hx, hy]

variable (A S Λ N ι) in
/-- An $`S \otimes_{A} \Lambda`-linear map out of $`S \otimes_{A} (\iota \to \Lambda)` is determined
by its values on the basis vectors $`1 \otimes \operatorname{single}_{i}(1)`, and these values are
arbitrary. -/
noncomputable def freeHomEquiv :
    (S ⊗[A] (ι → Λ) →ₗ[S ⊗[A] Λ] S ⊗[A] N) ≃ₗ[S] (ι → S ⊗[A] N) where
  toFun ψ i := ψ ((1 : S) ⊗ₜ Pi.single i 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun v :=
    { toFun x := ∑ i, TensorProduct.piRightHom A S S (fun _ : ι ↦ Λ) x i • v i
      map_add' x y := by simp only [map_add, Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' t x := by simp only [piRightHom_smul, mul_smul, Finset.smul_sum, RingHom.id_apply] }
  left_inv ψ := by
    ext m
    conv_rhs => rw [← sum_piRightHom_smul ((1 : S) ⊗ₜ m)]
    simp only [LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul]
  right_inv v := by
    funext j
    simp only [LinearMap.coe_mk, AddHom.coe_mk, TensorProduct.piRightHom_tmul]
    rw [Finset.sum_eq_single j (fun i _ hij ↦ by simp [Pi.single_eq_of_ne hij]) (by simp),
      Pi.single_eq_same, ← Algebra.TensorProduct.one_def, one_smul]

@[simp]
theorem freeHomEquiv_apply (ψ : S ⊗[A] (ι → Λ) →ₗ[S ⊗[A] Λ] S ⊗[A] N) (i : ι) :
    freeHomEquiv A S Λ N ι ψ i = ψ ((1 : S) ⊗ₜ Pi.single i 1) := (rfl)

@[simp]
theorem freeHomEquiv_symm_apply_tmul_single (v : ι → S ⊗[A] N) (i : ι) :
    (freeHomEquiv A S Λ N ι).symm v ((1 : S) ⊗ₜ Pi.single i 1) = v i :=
  congrFun ((freeHomEquiv A S Λ N ι).apply_symm_apply v) i

variable (A S Λ ι) in
/-- Central base change commutes with finite powers of {lean}`Λ`: the
$`S \otimes_{A} \Lambda`-linear equivalence
$`S \otimes_{A} (\iota \to \Lambda) \simeq (\iota \to S \otimes_{A} \Lambda)` of
{name}`TensorProduct.piRight`. -/
noncomputable def piRight : S ⊗[A] (ι → Λ) ≃ₗ[S ⊗[A] Λ] (ι → S ⊗[A] Λ) where
  __ := TensorProduct.piRight A S S fun _ : ι ↦ Λ
  map_smul' t x := funext (piRightHom_smul t x)

@[simp]
theorem piRight_tmul (s : S) (v : ι → Λ) : piRight A S Λ ι (s ⊗ₜ[A] v) = fun i ↦ s ⊗ₜ v i :=
  (rfl)

@[simp]
theorem piRight_symm_tmul (s : S) (v : ι → Λ) :
    (piRight A S Λ ι).symm (fun i ↦ s ⊗ₜ[A] v i) = s ⊗ₜ v :=
  TensorProduct.piRight_symm_apply A S S (fun _ : ι ↦ Λ) s v

@[simp]
theorem piRight_symm_single (s : S) (i : ι) (l : Λ) :
    (piRight A S Λ ι).symm (Pi.single i (s ⊗ₜ[A] l)) = s ⊗ₜ Pi.single i l :=
  TensorProduct.piRight_symm_single A S S (fun _ : ι ↦ Λ) s i l

omit [Fintype ι] [DecidableEq ι] in
/-- The comparison map is a base change for a finite free module: under evaluation at the
standard basis it is the base change $`N^i \to (S \otimes_{A} N)^i`. -/
private theorem isBaseChange_mapHom_pi [Finite ι] : IsBaseChange S (mapHom A S Λ (ι → Λ) N) := by
  classical
  cases nonempty_fintype ι
  let e : ((ι → Λ) →ₗ[Λ] N) ≃ₗ[A] (ι → N) := ((Pi.basisFun Λ ι).constr A).symm
  refine (IsBaseChange.iff_of_equiv_comm e (freeHomEquiv A S Λ N ι) ?_).mpr
    (IsBaseChange.pi (fun _ ↦ TensorProduct.mk A S N 1) fun _ ↦ TensorProduct.isBaseChange A N S)
  refine LinearMap.ext fun φ ↦ funext fun i ↦ ?_
  simp [e, freeHomEquiv]

/-- $`S \otimes_{A} (\iota \to \Lambda)` is a free $`S \otimes_{A} \Lambda`-module, with basis
$`1 \otimes \operatorname{single}_{i}(1)`. -/
instance {ι : Type*} [Finite ι] : Module.Free (S ⊗[A] Λ) (S ⊗[A] (ι → Λ)) := by
  classical
  cases nonempty_fintype ι
  exact .of_equiv (piRight A S Λ ι).symm

end Free

section Flat

variable [Module.Flat A S]

variable (A S Λ M N) in
/-- *Central flat base change of $`\operatorname{Hom}`.* For a flat {lean}`A`-algebra {lean}`S` and
a finitely presented {lean}`Λ`-module {lean}`M`, the $`S \otimes_{A} \Lambda`-linear maps
$`S \otimes_{A} M \to S \otimes_{A} N` are the base change to {lean}`S` of the {lean}`Λ`-linear maps
$`M \to N`, through $`\varphi \mapsto 1 \otimes \varphi`. -/
theorem isBaseChange_mapHom [Module.FinitePresentation Λ M] :
    IsBaseChange S (mapHom A S Λ M N) := by
  obtain ⟨n, m, π, g, hπ, hgπ⟩ := Module.FinitePresentation.exists_fin' Λ M
  -- `Hom(-, N)` turns the presentation `Λᵐ → Λⁿ → M → 0` and its base change into left exact
  -- sequences, and the comparison is a base change on the two free terms.
  have hgπ' : Function.Exact (map S g : _ →ₗ[S ⊗[A] Λ] S ⊗[A] (Fin n → Λ))
      (map S π : _ →ₗ[S ⊗[A] Λ] S ⊗[A] M) := by
    rw [coe_map, coe_map]
    exact lTensor_exact S hgπ hπ
  let f' : (S ⊗[A] M →ₗ[S ⊗[A] Λ] S ⊗[A] N) →ₗ[S]
      (S ⊗[A] (Fin n → Λ) →ₗ[S ⊗[A] Λ] S ⊗[A] N) := LinearMap.lcomp S _ (map S π)
  let g' : (S ⊗[A] (Fin n → Λ) →ₗ[S ⊗[A] Λ] S ⊗[A] N) →ₗ[S]
      (S ⊗[A] (Fin m → Λ) →ₗ[S ⊗[A] Λ] S ⊗[A] N) := LinearMap.lcomp S _ (map S g)
  have c₁ : (mapHom A S Λ (Fin n → Λ) N).comp (LinearMap.lcomp A N π) =
      (f'.restrictScalars A).comp (mapHom A S Λ M N) := LinearMap.ext fun φ ↦ map_comp φ π
  have c₂ : (mapHom A S Λ (Fin m → Λ) N).comp (LinearMap.lcomp A N g) =
      (g'.restrictScalars A).comp (mapHom A S Λ (Fin n → Λ) N) := LinearMap.ext fun φ ↦ map_comp φ g
  -- The targets are named: inferring them from the comparison maps is very slow.
  exact IsBaseChange.of_left_exact (N₁ := S ⊗[A] M →ₗ[S ⊗[A] Λ] S ⊗[A] N)
    (N₂ := S ⊗[A] (Fin n → Λ) →ₗ[S ⊗[A] Λ] S ⊗[A] N)
    (N₃ := S ⊗[A] (Fin m → Λ) →ₗ[S ⊗[A] Λ] S ⊗[A] N) S _ _ _ c₁ c₂ isBaseChange_mapHom_pi
    isBaseChange_mapHom_pi (hgπ.lcomp_of_surjective N hπ)
    (LinearMap.lcomp_injective_of_surjective π hπ)
    (hgπ'.lcomp_of_surjective _ (map_surjective S hπ))
    (LinearMap.lcomp_injective_of_surjective _ (map_surjective S hπ))

variable (A S Λ M N) in
/-- The {lean}`S`-linear equivalence
$`S \otimes_{A} \operatorname{Hom}_{\Lambda}(M, N) \simeq \operatorname{Hom}_{S \otimes_{A} \Lambda}(S \otimes_{A} M, S \otimes_{A} N)`
for a flat {lean}`A`-algebra {lean}`S` and a finitely presented {lean}`Λ`-module {lean}`M`, sending
$`s \otimes \varphi` to $`s \cdot \operatorname{map}(S, \varphi)`. -/
noncomputable def homEquiv [Module.FinitePresentation Λ M] :
    S ⊗[A] (M →ₗ[Λ] N) ≃ₗ[S] (S ⊗[A] M →ₗ[S ⊗[A] Λ] S ⊗[A] N) :=
  (isBaseChange_mapHom A S Λ M N).equiv

@[simp]
theorem homEquiv_tmul [Module.FinitePresentation Λ M] (s : S) (φ : M →ₗ[Λ] N) :
    homEquiv A S Λ M N (s ⊗ₜ φ) = s • map S φ :=
  IsBaseChange.equiv_tmul _ s φ

@[simp]
theorem homEquiv_symm_map [Module.FinitePresentation Λ M] (φ : M →ₗ[Λ] N) :
    (homEquiv A S Λ M N).symm (map S φ) = 1 ⊗ₜ φ :=
  IsBaseChange.equiv_symm_apply _ φ

/-- {name}`homEquiv` is compatible with composition by a {lean}`Λ`-linear map $`\psi : N \to P`. -/
theorem homEquiv_lTensor_compRight [Module.FinitePresentation Λ M] (ψ : N →ₗ[Λ] P)
    (x : S ⊗[A] (M →ₗ[Λ] N)) :
    homEquiv A S Λ M P ((LinearMap.compRight A ψ).lTensor S x) =
      map S ψ ∘ₗ homEquiv A S Λ M N x := by
  induction x using TensorProduct.inductionOn with
  | tmul s φ => simp [map_comp, LinearMap.comp_smul]
  | add x y hx hy => simp only [map_add, hx, hy, LinearMap.comp_add]

/-- If $`S \otimes_{A} M` is projective and $`\pi : \Lambda^n \to M` is onto, then composition with
{lean}`π` becomes onto after base change:
$`\operatorname{Hom}(S \otimes_{A} M, S \otimes_{A} \Lambda^n) \to \operatorname{Hom}(S \otimes_{A} M, S \otimes_{A} M)`
is onto. -/
private theorem surjective_lTensor_compRight [Module.FinitePresentation Λ M]
    [Module.Projective (S ⊗[A] Λ) (S ⊗[A] M)] {n : ℕ} {π : (Fin n → Λ) →ₗ[Λ] M}
    (hπ : Function.Surjective π) :
    Function.Surjective ((LinearMap.compRight A π :
      (M →ₗ[Λ] (Fin n → Λ)) →ₗ[A] (M →ₗ[Λ] M)).lTensor S) := by
  intro y
  obtain ⟨χ, hχ⟩ :=
    Module.projective_lifting_property (map S π) (homEquiv A S Λ M M y) (map_surjective S hπ)
  refine ⟨(homEquiv A S Λ M (Fin n → Λ)).symm χ, (homEquiv A S Λ M M).injective ?_⟩
  rw [homEquiv_lTensor_compRight, LinearEquiv.apply_symm_apply, hχ]

section Faithful

variable [Module.Finite A M] [FaithfulSMul Λ M]

variable (A S Λ M) in
/-- *Faithfulness survives flat base change.* If {lean}`Λ` acts faithfully on a finitely generated
{lean}`A`-module {lean}`M` and {lean}`S` is a flat {lean}`A`-algebra, then $`S \otimes_{A} \Lambda`
acts faithfully on $`S \otimes_{A} M`: the action map
$`S \otimes_{A} \Lambda \to \operatorname{End}_S(S \otimes_{A} M)` is injective. -/
theorem lsmul_injective : Function.Injective (lsmul A S Λ M) := by
  have hρ : Function.Injective (Algebra.lsmul A A M : Λ →ₐ[A] Module.End A M) := fun _ _ h ↦
    FaithfulSMul.eq_of_smul_eq_smul fun m ↦ LinearMap.congr_fun h m
  -- The action map factors as the base change of `Λ → End_A(M)`, injective by flatness, followed
  -- by the comparison `S ⊗[A] End_A(M) → End_S(S ⊗[A] M)`.
  have h : ⇑(lsmul A S Λ M) =
      LinearMap.tensorProduct A S M M ∘ (Algebra.lsmul A A M).toLinearMap.lTensor S := by
    ext x
    induction x using TensorProduct.inductionOn with
    | tmul s l => simp [lsmul_tmul]
    | add x y hx hy => simp_all
  rw [h]
  exact (LinearMap.tensorProduct_injective A S M M).comp
    (Module.Flat.lTensor_preserves_injective_linearMap _ hρ)

/-- If {lean}`Λ` acts faithfully on a finitely generated {lean}`A`-module {lean}`M` and {lean}`S` is
flat over {lean}`A`, then $`S \otimes_{A} \Lambda` acts faithfully on $`S \otimes_{A} M`. -/
instance : FaithfulSMul (S ⊗[A] Λ) (S ⊗[A] M) where
  eq_of_smul_eq_smul h := lsmul_injective A S Λ M (LinearMap.ext h)

end Faithful

end Flat

variable (S) in
/-- *Faithfully flat descent of projectivity.* A finitely presented {lean}`Λ`-module {lean}`M` is
projective if $`S \otimes_{A} M` is a projective $`S \otimes_{A} \Lambda`-module for a faithfully
flat {lean}`A`-algebra {lean}`S`. -/
theorem projective_of_faithfullyFlat [Module.FaithfullyFlat A S] [Module.FinitePresentation Λ M]
    [Module.Projective (S ⊗[A] Λ) (S ⊗[A] M)] : Module.Projective Λ M := by
  obtain ⟨n, π, hπ⟩ := Module.Finite.exists_fin' Λ M
  -- `π` splits as soon as composition with `π` is onto `Hom(M, M)`, which faithful flatness
  -- reflects from the base change.
  obtain ⟨σ, hσ⟩ := (Module.FaithfullyFlat.lTensor_surjective_iff_surjective A S _).mp
    (surjective_lTensor_compRight (S := S) hπ) LinearMap.id
  exact Module.Projective.of_split σ π hσ

/-- If every {lean}`S i ⊗[A] M` is projective and $`\pi : \Lambda^n \to M` is onto, then the
cokernel of composition with {lean}`π`, as a map
$`\operatorname{Hom}_{\Lambda}(M, \Lambda^n) \to \operatorname{Hom}_{\Lambda}(M, M)`, vanishes after
every base change $`S i \otimes_{A} -`. -/
private theorem subsingleton_lTensor_cokernel_compRight {ι : Type*} (S : ι → Type*)
    [∀ i, CommRing (S i)] [∀ i, Algebra A (S i)] [∀ i, Module.Flat A (S i)]
    [Module.FinitePresentation Λ M] [∀ i, Module.Projective (S i ⊗[A] Λ) (S i ⊗[A] M)]
    {n : ℕ} {π : (Fin n → Λ) →ₗ[Λ] M} (hπ : Function.Surjective π) (i : ι) :
    Subsingleton (S i ⊗[A] ((M →ₗ[Λ] M) ⧸ LinearMap.range (LinearMap.compRight A π :
      (M →ₗ[Λ] (Fin n → Λ)) →ₗ[A] (M →ₗ[Λ] M)))) := by
  refine subsingleton_of_forall_eq 0 fun y ↦ ?_
  obtain ⟨x, rfl⟩ := LinearMap.lTensor_surjective (S i) (Submodule.mkQ_surjective _) y
  obtain ⟨z, rfl⟩ := surjective_lTensor_compRight (S := S i) hπ x
  rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp, LinearMap.range_mkQ_comp,
    LinearMap.lTensor_zero, LinearMap.zero_apply]

universe v in
/-- *Descent of projectivity along a detecting family.* Let {lean}`A` be noetherian, and let $`S(i)`
be flat {lean}`A`-algebras that jointly detect the vanishing of finitely generated
{lean}`A`-modules: a finitely generated {lean}`A`-module $`C` vanishes as soon as every
$`S i \otimes_{A} C` does. For flat $`S(i)` this is the same as jointly detecting exactness of
sequences of finitely generated {lean}`A`-modules. A finitely presented {lean}`Λ`-module {lean}`M`
that is finite over {lean}`A` is projective if every $`S i \otimes_{A} M` is a projective
$`S i \otimes_{A} \Lambda`-module.

The detection hypothesis is only used for {lean}`A`-modules in the universe of {lean}`M`. -/
theorem projective_of_forall_projective {M : Type v} [AddCommGroup M] [Module A M] [Module Λ M]
    [IsScalarTower A Λ M] {ι : Type*} (S : ι → Type*) [∀ i, CommRing (S i)]
    [∀ i, Algebra A (S i)] [∀ i, Module.Flat A (S i)]
    (hS : ∀ (C : Type v) [AddCommGroup C] [Module A C] [Module.Finite A C],
      (∀ i, Subsingleton (S i ⊗[A] C)) → Subsingleton C)
    [IsNoetherianRing A] [Module.Finite A M] [Module.FinitePresentation Λ M]
    [∀ i, Module.Projective (S i ⊗[A] Λ) (S i ⊗[A] M)] : Module.Projective Λ M := by
  obtain ⟨n, π, hπ⟩ := Module.Finite.exists_fin' Λ M
  -- `M →ₗ[Λ] M` embeds into the finitely generated `A`-module `(Fin n → Λ) →ₗ[Λ] M`.
  have : IsNoetherian A (M →ₗ[Λ] M) :=
    isNoetherian_of_injective (LinearMap.lcomp A M π) (LinearMap.lcomp_injective_of_surjective π hπ)
  -- The cokernel of composition with `π` is finitely generated and vanishes after every base
  -- change, so it vanishes.
  obtain ⟨σ, hσ⟩ := LinearMap.range_eq_top.mp (Submodule.Quotient.subsingleton_iff.mp
    (hS _ (subsingleton_lTensor_cokernel_compRight S hπ))) LinearMap.id
  exact Module.Projective.of_split σ π hσ

universe v in
/-- *Descent of projectivity along a family detecting all modules.* Let $`S(i)` be flat
{lean}`A`-algebras that jointly detect the vanishing of arbitrary {lean}`A`-modules: an
{lean}`A`-module $`C` vanishes as soon as every $`S i \otimes_{A} C` does. A finitely presented
{lean}`Λ`-module {lean}`M` is projective if every $`S i \otimes_{A} M` is a projective
$`S i \otimes_{A} \Lambda`-module. Unlike
{name}`TauCeti.CentralBaseChange.projective_of_forall_projective`, no finiteness over {lean}`A` is
needed.

The detection hypothesis is only used for {lean}`A`-modules in the universe of {lean}`M`. -/
theorem projective_of_forall_projective_of_forall_subsingleton {M : Type v} [AddCommGroup M]
    [Module A M] [Module Λ M] [IsScalarTower A Λ M] {ι : Type*} (S : ι → Type*)
    [∀ i, CommRing (S i)] [∀ i, Algebra A (S i)] [∀ i, Module.Flat A (S i)]
    (hS : ∀ (C : Type v) [AddCommGroup C] [Module A C],
      (∀ i, Subsingleton (S i ⊗[A] C)) → Subsingleton C)
    [Module.FinitePresentation Λ M] [∀ i, Module.Projective (S i ⊗[A] Λ) (S i ⊗[A] M)] :
    Module.Projective Λ M := by
  obtain ⟨n, π, hπ⟩ := Module.Finite.exists_fin' Λ M
  -- The cokernel of composition with `π` vanishes after every base change, so it vanishes.
  obtain ⟨σ, hσ⟩ := LinearMap.range_eq_top.mp (Submodule.Quotient.subsingleton_iff.mp
    (hS _ (subsingleton_lTensor_cokernel_compRight S hπ))) LinearMap.id
  exact Module.Projective.of_split σ π hσ

end TauCeti.CentralBaseChange
