/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.ZMod.Dual
public import TauCeti.Topology.Algebra.GroupAction.InternalHom.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Double duality for internal homs of discrete modules

Let a group $`G` act on additive monoids $`M` and $`N`, and let
$`\operatorname{InternalHom}(G, M, N)` be the internal hom of additive homomorphisms from $`M` to
$`N` with its conjugation action. Evaluation

$`\operatorname{eval} : m \mapsto (\varphi \mapsto \varphi(m))`

is a $`G`-equivariant additive homomorphism from $`M` to the double internal dual
$`\operatorname{InternalHom}(G, \operatorname{InternalHom}(G, M, N), N)`, and it is natural in $`M`:
precomposing twice with an equivariant additive homomorphism $`f` from $`M` to $`M'` carries
$`\operatorname{eval}(m)` to $`\operatorname{eval}(f(m))`. When {forward_lean}`N = ZMod n` for
$`n \ne 0` and $`M` is killed by $`n`, evaluation is injective, because the homomorphisms to
{forward_lean}`ZMod n` separate the points of $`M`; when $`M` is moreover finite it is bijective, by
counting: the internal hom $`\operatorname{InternalHom}(G, M, \operatorname{ZMod}(n))` has the order
of $`M`. So a finite discrete $`G`-module killed by $`n` is canonically and equivariantly its own
double dual, which is what identifies the dual of the dual of a short exact sequence of such modules
with the sequence itself, and what turns the duality statements about a module $`M` into statements
about its dual $`\operatorname{InternalHom}(G, M, \operatorname{ZMod}(n))`. The coefficient systems
$`\mathbb{Z}/p^i` of a pro-$`p` group are the case $`n = p^i`.

## Main definitions

* {forward}`TauCeti.InternalHom.eval`: the evaluation map from $`M` to
  $`\operatorname{InternalHom}(G, \operatorname{InternalHom}(G, M, N), N)`, additive and
  $`G`-equivariant, with {forward}`TauCeti.InternalHom.evalPairing_eval` as its defining equation
  and {forward}`TauCeti.InternalHom.precomp_precomp_eval` as its naturality.

## Main results

* {forward}`TauCeti.InternalHom.natCard_of_addEquiv_zmod`:
  $`|\operatorname{InternalHom}(G, M, N)| = |M|` for $`M` killed by $`n \ne 0` and values in any
  additive group $`N \simeq_{+} \operatorname{ZMod}(n)`.
* {forward}`TauCeti.InternalHom.eval_injective_of_addEquiv_zmod` and
  {forward}`TauCeti.InternalHom.eval_bijective_of_addEquiv_zmod`: evaluation into the double dual
  with values in any additive group $`N \simeq_{+} \operatorname{ZMod}(n)`, whatever the action of
  $`G` on $`N`, is injective on a module killed by $`n \ne 0`, and bijective when that module is
  finite. The untwisted coefficients {forward_lean}`ZMod n` are the case where $`e` is
  {name}`AddEquiv.refl`, and the twisted coefficients $`\mathbb{Z}/p^i` of a character are the case
  in use.
-/

public section

namespace TauCeti.InternalHom

section Eval

variable (G : Type*) [Group G] (M : Type*) [AddMonoid M] [DistribMulAction G M]
  (N : Type*) [AddCommMonoid N] [DistribMulAction G N]

/-- *Evaluation into the double dual.* The equivariant additive homomorphism
{lean}`M →+[G] InternalHom G (InternalHom G M N) N` sending $`m` to $`\varphi \mapsto \varphi m`.
Its values are characterized by {forward}`evalPairing_eval`, and it is natural in {lean}`M` by
{forward}`precomp_precomp_eval`. -/
def eval : M →+[G] InternalHom G (InternalHom G M N) N where
  toFun m := of G ((evalPairing G).flip m)
  map_smul' g m := by
    ext φ
    simp [homAction_apply]
  map_zero' := by
    ext
    simp
  map_add' _ _ := by
    ext
    simp

variable {G M N}

/-- Forgetting the action, {lean}`eval G M N m` is the flipped evaluation pairing at {lean}`m`, the
additive homomorphism $`\varphi \mapsto \varphi m` on {lean}`InternalHom G M N`. -/
@[simp]
theorem toAddMonoidHom_eval (m : M) :
    (eval G M N m).toAddMonoidHom = (evalPairing G).flip m := (rfl)

/-- Evaluation into the double dual evaluates:
{lean}`evalPairing G (eval G M N m) φ = evalPairing G φ m`. Not a {tactic}`simp` lemma, since
{name}`evalPairing_apply` already rewrites its left-hand side to {name}`toAddMonoidHom_eval`. -/
theorem evalPairing_eval (m : M) (φ : InternalHom G M N) :
    evalPairing G (eval G M N m) φ = evalPairing G φ m := by
  rw [evalPairing_apply, toAddMonoidHom_eval, AddMonoidHom.flip_apply]

/-- Evaluation into the double dual is natural in the module: for an equivariant
{lean}`f : M →+[G] M'`, precomposing twice with {lean}`f` carries {lean}`eval G M N m` to
{lean}`eval G M' N (f m)`. -/
theorem precomp_precomp_eval {M' : Type*} [AddMonoid M'] [DistribMulAction G M'] (f : M →+[G] M')
    (m : M) : precomp G (precomp G f) (eval G M N m) = eval G M' N (f m) := by
  ext φ
  simp

end Eval

section ZMod

variable {G : Type*} {M : Type*} [AddCommGroup M] {n : ℕ} [NeZero n]

section AddEquivZMod

variable {N : Type*} [AddCommGroup N] (e : N ≃+ ZMod n)
include e

/-- *The internal dual of a module killed by {lean}`n` has the same order*, for values in any
additive group {lean}`N ≃+ ZMod n`. -/
theorem natCard_of_addEquiv_zmod (hM : ∀ x : M, n • x = 0) :
    Nat.card (InternalHom G M N) = Nat.card M := by
  rw [← e.natCard_addMonoidHom_zmod hM]
  exact Nat.card_congr ⟨toAddMonoidHom, of G, fun _ => rfl, fun _ => rfl⟩

variable [Group G] [DistribMulAction G M] [DistribMulAction G N]

/-- For a module {lean}`M` killed by $`n \ne 0`, evaluation into the double dual with values in any
additive group {lean}`N ≃+ ZMod n` is injective: the homomorphisms {lean}`M →+ N` separate the
points of {lean}`M`. -/
theorem eval_injective_of_addEquiv_zmod (hM : ∀ x : M, n • x = 0) :
    Function.Injective (eval G M N) := by
  refine (injective_iff_map_eq_zero _).2 fun m hm => by_contra fun hne => ?_
  obtain ⟨f, hf⟩ := exists_addMonoidHom_zmod_apply_ne_zero hM hne
  refine hf ((AddEquiv.map_eq_zero_iff e.symm).1 ?_)
  have := congrArg (fun χ : InternalHom G (InternalHom G M N) N =>
    evalPairing G χ (of G (e.symm.toAddMonoidHom.comp f))) hm
  simpa only [evalPairing_apply, toAddMonoidHom_eval, AddMonoidHom.flip_apply, map_zero,
    AddMonoidHom.zero_apply, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom] using this

/-- *Double duality.* For a finite module {lean}`M` killed by $`n \ne 0`, evaluation into the double
dual with values in any additive group {lean}`N ≃+ ZMod n` is bijective: {lean}`M` is equivariantly
its own double dual. -/
theorem eval_bijective_of_addEquiv_zmod [Finite M] (hM : ∀ x : M, n • x = 0) :
    Function.Bijective (eval G M N) := by
  have : Finite N := Finite.of_equiv _ e.symm.toEquiv
  have hN : ∀ y : N, n • y = 0 := fun y => by
    rw [← e.map_eq_zero_iff, map_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  refine (eval_injective_of_addEquiv_zmod e hM).bijective_of_nat_card_le ?_
  rw [natCard_of_addEquiv_zmod e (nsmul_eq_zero hN), natCard_of_addEquiv_zmod e hM]

end AddEquivZMod

end ZMod

end TauCeti.InternalHom
