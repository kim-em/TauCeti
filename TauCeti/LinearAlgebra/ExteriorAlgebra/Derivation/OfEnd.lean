/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.ExteriorAlgebra.Grading
public import Mathlib.LinearAlgebra.ExteriorPower.Basic
public import TauCeti.Algebra.Lie.Derivation.Basic
import TauCeti.Algebra.BigOperators.Ring.List
import TauCeti.Algebra.DirectSum.Internal
import TauCeti.LinearAlgebra.ExteriorAlgebra.Derivation.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Derivations of an exterior algebra induced by endomorphisms

A linear endomorphism $`f` of a module $`M` over a commutative ring $`R` extends uniquely to a
derivation of the exterior algebra $`\bigwedge M`, sending each generator $`\iota m` to
$`\iota(f(m))`. On a decomposable wedge it differentiates one factor at a time,

$`f(m_1 \wedge \cdots \wedge m_k) = \sum_i m_1 \wedge \cdots \wedge f(m_i) \wedge \cdots \wedge m_k`,

so it preserves each exterior power $`\bigwedge^k M`, where it is the infinitesimal action
$`\operatorname{lieMap}(k, f)`. The assignment $`f \mapsto` (its derivation) is a homomorphism of
Lie algebras from {name}`Module.End` $`R` $`M`, with the commutator bracket, to the derivation Lie
algebra of $`\bigwedge M`; this is the exterior counterpart of
{name (scope := "TauCeti.LinearAlgebra.SymmetricAlgebra.Derivation.OfEnd")}`SymmetricAlgebra.derivationOfEnd`.

Specialising $`f` to the endomorphisms $`[x, -]` of a Lie module gives the action of a Lie algebra
on the exterior algebra of the module by derivations, available as the scoped Lie module structure
{forward}`ExteriorAlgebra.LieAction.instLieRingModule`. For the adjoint representation of a Lie
algebra $`\mathfrak{g}` this is the action on $`\bigwedge \mathfrak{g}` whose invariants
$`(\bigwedge \mathfrak{g})^{\mathfrak{g}}` enter Kostant's description of the Clifford algebra of
$`\mathfrak{g}`.

## Main definitions and results

* {forward}`ExteriorAlgebra.derivationOfEnd`: the Lie algebra homomorphism from {name}`Module.End`
  $`R` $`M` to the derivations of {name}`ExteriorAlgebra` $`R` $`M`.
* {forward}`ExteriorAlgebra.derivationOfEnd_ι`: the induced derivation sends $`\iota m` to
  $`\iota(f(m))`.
* {forward}`ExteriorAlgebra.eq_derivationOfEnd`: it is the only derivation doing so.
* {forward}`ExteriorAlgebra.derivationOfEnd_ιMulti`: the derivation rule on a decomposable wedge.
* {forward}`ExteriorAlgebra.derivationOfEnd_mem_exteriorPower`: the induced derivation preserves
  each exterior power $`\bigwedge^k M`.
* {forward}`ExteriorAlgebra.derivationOfEnd_decompose`: it commutes with the projections onto the
  exterior powers.
* {forward}`ExteriorAlgebra.LieAction.instLieRingModule`,
  {forward}`ExteriorAlgebra.LieAction.lie_def`: for a Lie module $`M` over $`L`, the scoped action
  of $`L` on $`\bigwedge M` by the derivations {forward}`ExteriorAlgebra.derivationOfEnd` $`R` $`M`
  applied to {name}`LieModule.toEnd` $`R` $`L` $`M` $`x`.

## References

* N. Bourbaki, _Algebra_, Chapter III, §10.
-/

public section

namespace ExteriorAlgebra

open TauCeti

attribute [local instance 100] LieRing.ofAssociativeRing

variable (R : Type*) {M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- The derivation of $`\bigwedge M` extending {lean}`f`: the untwisted
{name}`ExteriorAlgebra.liftTwistedDerivation` with zero degree-zero part, bundled with its Leibniz
rule. -/
private noncomputable def derivationOfEndFun (f : Module.End R M) :
    derivationLieAlgebra R (ExteriorAlgebra R M) :=
  ⟨liftTwistedDerivation (AlgHom.id R (ExteriorAlgebra R M)) 0 (by simp) (ι R ∘ₗ f) (by simp)
      (fun m ↦ by simp [ι_add_mul_swap]),
    mem_derivationLieAlgebra.2 fun x y ↦ by
      rw [liftTwistedDerivation_mul, AlgHom.id_apply]⟩

variable {R}

/-- A derivation of $`\bigwedge M` sending each $`\iota m` to $`\iota(f(m))` is
{lean}`derivationOfEndFun R f`. -/
private theorem eq_derivationOfEndFun {f : Module.End R M}
    {D : derivationLieAlgebra R (ExteriorAlgebra R M)}
    (hD : ∀ m, (D : Module.End R (ExteriorAlgebra R M)) (ι R m) = ι R (f m)) :
    D = derivationOfEndFun R f :=
  Subtype.ext <| liftTwistedDerivation_unique _ _ _ _ _ _
    (fun s ↦ by simp) hD (derivationLieAlgebra.leibniz D)

variable (R M)

/-- The derivation of {lean}`ExteriorAlgebra R M` induced by a linear endomorphism $`f` of
{lean}`M`: the unique derivation sending each generator $`\iota m` to $`\iota(f(m))`. The assignment
is a homomorphism of Lie algebras from {lean}`Module.End R M`, with the commutator bracket, to the
derivation Lie algebra. -/
noncomputable def derivationOfEnd :
    Module.End R M →ₗ⁅R⁆ derivationLieAlgebra R (ExteriorAlgebra R M) where
  toFun := derivationOfEndFun R
  map_add' f g := (eq_derivationOfEndFun fun m ↦ by simp [derivationOfEndFun]).symm
  map_smul' r f := (eq_derivationOfEndFun fun m ↦ by simp [derivationOfEndFun]).symm
  map_lie' {f g} :=
    (eq_derivationOfEndFun fun m ↦ by simp [Ring.lie_def, derivationOfEndFun]).symm

variable {R M}

/-- The derivation induced by {lean}`f` sends the generator $`\iota m` to $`\iota(f(m))`. -/
@[simp]
theorem derivationOfEnd_ι (f : Module.End R M) (m : M) :
    (derivationOfEnd R M f : Module.End R (ExteriorAlgebra R M)) (ι R m) = ι R (f m) := by
  simp [derivationOfEnd, derivationOfEndFun]

/-- *Uniqueness*: a derivation of $`\bigwedge M` sending each generator $`\iota m` to $`\iota(f(m))`
is the derivation induced by {lean}`f`. -/
theorem eq_derivationOfEnd {f : Module.End R M} {D : derivationLieAlgebra R (ExteriorAlgebra R M)}
    (hD : ∀ m, (D : Module.End R (ExteriorAlgebra R M)) (ι R m) = ι R (f m)) :
    D = derivationOfEnd R M f :=
  eq_derivationOfEndFun hD

/-- *The derivation rule on a decomposable wedge*: the derivation induced by {lean}`f`
differentiates one factor at a time. -/
@[simp]
theorem derivationOfEnd_ιMulti (f : Module.End R M) {n : ℕ} (v : Fin n → M) :
    (derivationOfEnd R M f : Module.End R (ExteriorAlgebra R M)) (ιMulti R n v) =
      ∑ i, ιMulti R n (Function.update v i (f (v i))) := by
  simp only [ιMulti_apply]
  rw [map_prod_ofFn_of_leibniz _ (derivationLieAlgebra.leibniz (derivationOfEnd R M f))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [derivationOfEnd_ι, ← Function.comp_def (ι R) v, ← Function.comp_update]
  rfl

/-- *The derivation induced by {lean}`f` preserves degrees*: it maps each exterior power
$`\bigwedge^k M` into itself. -/
theorem derivationOfEnd_mem_exteriorPower (f : Module.End R M) {k : ℕ} {x : ExteriorAlgebra R M}
    (hx : x ∈ ⋀[R]^k M) :
    (derivationOfEnd R M f : Module.End R (ExteriorAlgebra R M)) x ∈ ⋀[R]^k M :=
  liftTwistedDerivation_mem_exteriorPower _ _ _ _ _ _ (r := 0)
    (fun m ↦ by simp) (fun s ↦ by simp) (fun m ↦ by simp) hx

/-- *The derivation induced by {lean}`f` commutes with the projections onto the exterior powers.* -/
theorem derivationOfEnd_decompose (f : Module.End R M) (x : ExteriorAlgebra R M) (k : ℕ) :
    (derivationOfEnd R M f : Module.End R (ExteriorAlgebra R M))
        (DirectSum.decompose (fun i : ℕ ↦ ⋀[R]^i M) x k) =
      DirectSum.decompose (fun i : ℕ ↦ ⋀[R]^i M)
        ((derivationOfEnd R M f : Module.End R (ExteriorAlgebra R M)) x) k :=
  DirectSum.map_decompose_shift (fun i : ℕ ↦ ⋀[R]^i M) (fun i : ℕ ↦ ⋀[R]^i M)
    (derivationOfEnd R M f : Module.End R (ExteriorAlgebra R M)).toAddMonoidHom id
    Function.injective_id (fun _ _ hy ↦ derivationOfEnd_mem_exteriorPower f hy) k x

namespace LieAction

variable (R M) (L : Type*) [LieRing L] [LieAlgebra R L] [LieRingModule L M] [LieModule R L M]

/-- *The exterior algebra of a Lie module.* {lean}`L` acts on $`\bigwedge M` through the derivations
{lean}`fun x : L => ExteriorAlgebra.derivationOfEnd R M (LieModule.toEnd R L M x)` extending its
action on {lean}`M`.
Scoped, like Kostant's spinor module
{name (scope := "TauCeti.RepresentationTheory.Spin.Kostant")}`TauCeti.SpinPolarizationData.kostantSpinLieRingModule`:
an exterior algebra can carry other
{lean}`L`-module structures. -/
noncomputable scoped instance instLieRingModule : LieRingModule L (ExteriorAlgebra R M) :=
  LieRingModule.compLieHom _ ((derivationLieAlgebra R (ExteriorAlgebra R M)).incl.comp
    ((derivationOfEnd R M).comp (LieModule.toEnd R L M)))

/-- The exterior algebra of a Lie module is a Lie module over the base ring. -/
noncomputable scoped instance instLieModule : LieModule R L (ExteriorAlgebra R M) :=
  LieModule.compLieHom _ _

variable {R L M}

/-- *The defining equation of the exterior algebra of a Lie module*: {lean}`x` acts by the
derivation extending its action on {lean}`M`. -/
@[simp, grind =]
theorem lie_def (x : L) (y : ExteriorAlgebra R M) :
    ⁅x, y⁆ =
      (derivationOfEnd R M (LieModule.toEnd R L M x) : Module.End R (ExteriorAlgebra R M)) y :=
  rfl

end LieAction

end ExteriorAlgebra
