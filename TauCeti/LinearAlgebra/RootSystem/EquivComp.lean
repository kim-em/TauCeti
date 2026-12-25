/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.RootSystem.Hom
import scripts.DocRoles

set_option doc.verso true

/-!
# Composing, inverting and conjugating equivalences of root pairings

Equivalences of root pairings form a groupoid: {name}`RootPairing.Equiv.comp` composes them,
{name}`RootPairing.Equiv.id` is the identity and {name}`RootPairing.Equiv.symm` inverts. This file
records the laws of that groupoid which relate composition and inversion, together with the weight-
and coweight-space linear equivalences of a composite.

Conjugation by an equivalence $`e` from $`P` to $`Q` (a {name}`RootPairing.Equiv`) is then built out
of those laws: it carries an automorphism $`g` of $`P` to $`e \circ g \circ e^{-1}`, an automorphism
of $`Q`, and does so compatibly with the group structures, with the weight-space, coweight-space and
index-set data of an automorphism, and with the actions of the automorphism groups on weight vectors
and on root indices.

The statements are about two or three root pairings with unrelated index sets, weight spaces and
coweight spaces; nothing here needs any finiteness, reducedness or crystallographic hypothesis,
except the evaluation lemmas for Mathlib's constructor {name}`RootPairing.Equiv.mk'`, whose own
definition needs them. Laws about a single pairing are already available from the {name}`Group` (on
{name}`RootPairing.Equiv` from $`P` to $`P`) instance, so they are not restated here; only their
translation into the weight maps and index permutations of products and powers of automorphisms is
recorded.

## Main definitions

* {forward}`RootPairing.Equiv.autCongr`: conjugation by an equivalence, as a group isomorphism
  $`\operatorname{Aut}(P) \simeq_{*} \operatorname{Aut}(Q)`.
* {forward}`RootPairing.mapDual` and {forward}`RootPairing.equivMapDual`: pushforward of $`P` along
  $`e : \iota \simeq \iota_2` and $`f`, an $`R`-linear equivalence from $`M` to $`M_2` onto $`M_2`
  paired with its dual $`\operatorname{Hom}_R(M_2, R)` ({name}`Module.Dual`) by evaluation, and
  the canonical equivalence a {name}`RootPairing.Equiv`
  from $`P` to {forward}`RootPairing.mapDual` of $`P` along $`e` and $`f`.

## Main results

* {forward}`RootPairing.Equiv.self_comp_symm` and {forward}`RootPairing.Equiv.symm_comp_self`: an
  equivalence composes with its inverse to the identity, in both orders.
* {forward}`RootPairing.Equiv.symm_comp`: the inverse of a composite is the composite of the
  inverses in the reverse order.
* {forward}`RootPairing.Equiv.weightEquiv_comp` and {forward}`RootPairing.Equiv.coweightEquiv_comp`:
  the weight- and coweight-space equivalences of a composite.
* {forward}`RootPairing.Equiv.weightEquiv_autCongr_apply`,
  {forward}`RootPairing.Equiv.coweightEquiv_autCongr_apply` and
  {forward}`RootPairing.Equiv.indexEquiv_autCongr_apply`: the weight-space map, the coweight-space
  map and the index permutation of a conjugated automorphism are the conjugates of the originals.
* {forward}`RootPairing.Equiv.smul_index_eq_indexEquiv`: an automorphism acts on root indices
  through its index permutation.
* {forward}`RootPairing.Equiv.autCongr_smul` and {forward}`RootPairing.Equiv.autCongr_smul_index`:
  conjugation transports the actions on weight vectors and on root indices.
* {forward}`RootPairing.Equiv.autCongr_id` and {forward}`RootPairing.Equiv.autCongr_comp`:
  conjugation is functorial.
* {forward}`RootPairing.Equiv.indexEquiv_pow` and {forward}`RootPairing.Equiv.weightMap_pow`: the
  index permutation and the weight map of a power of an automorphism are the powers of those of the
  automorphism.
* {forward}`RootPairing.Hom.weightMap_comp_of_indexEquiv`,
  {forward}`RootPairing.Hom.indexEquiv_apply_of_weightMap_comp`,
  {forward}`RootPairing.Equiv.weightEquiv_comp_weightMap_of_indexEquiv`, and
  {forward}`RootPairing.Equiv.indexEquiv_apply_of_weightEquiv_comp_weightMap`: intertwining of
  weight-space endomorphisms and root-index permutations.
* {forward}`RootPairing.Equiv.indexEquiv_comm_of_commute` and
  {forward}`RootPairing.Equiv.weightEquiv_comp_weightMap_of_commute`: an automorphism commuting with
  $`\sigma` intertwines $`\sigma` with itself on root indices and on weights.
* {forward}`RootPairing.Equiv.weightMap_mk'_apply` and {forward}`RootPairing.Equiv.indexEquiv_mk'`:
  the equivalence built by {name}`RootPairing.Equiv.mk'` from a root-preserving linear equivalence
  has that linear equivalence as its weight-space map and the given bijection as its index map.

## References

* N. Bourbaki, _Lie Groups and Lie Algebras, Chapters 4--6_, Ch. VI, §1.
-/

public section

namespace RootPairing.Equiv

variable {ι ι₂ ι₃ R M N M₂ N₂ M₃ N₃ : Type*} [CommRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup M₂] [Module R M₂] [AddCommGroup N₂] [Module R N₂]
  [AddCommGroup M₃] [Module R M₃] [AddCommGroup N₃] [Module R N₃]
  {P : RootPairing ι R M N} {Q : RootPairing ι₂ R M₂ N₂} {S : RootPairing ι₃ R M₃ N₃}

/-- An equivalence of root pairings composed with its inverse is the identity of the target. -/
@[simp]
theorem self_comp_symm (e : P.Equiv Q) :
    RootPairing.Equiv.comp e (RootPairing.Equiv.symm P Q e) = RootPairing.Equiv.id Q := by
  ext x <;> simp

/-- The inverse of an equivalence of root pairings composed with it is the identity of the
source. -/
@[simp]
theorem symm_comp_self (e : P.Equiv Q) :
    RootPairing.Equiv.comp (RootPairing.Equiv.symm P Q e) e = RootPairing.Equiv.id P := by
  ext x <;> simp

/-- The weight-space equivalence of a composite is the composite of the weight-space
equivalences. -/
@[simp]
theorem weightEquiv_comp (e : P.Equiv Q) (f : Q.Equiv S) :
    weightEquiv (RootPairing.Equiv.comp f e) = e.weightEquiv ≪≫ₗ f.weightEquiv :=
  LinearEquiv.ext fun _ ↦ rfl

/-- The coweight-space equivalence of a composite is the composite of the coweight-space
equivalences, in the reverse order. -/
@[simp]
theorem coweightEquiv_comp (e : P.Equiv Q) (f : Q.Equiv S) :
    RootPairing.Equiv.coweightEquiv (RootPairing.Equiv.comp f e) =
      f.coweightEquiv ≪≫ₗ e.coweightEquiv :=
  LinearEquiv.ext fun _ ↦ rfl

/-- The inverse of a composite of equivalences is the composite of the inverses, in the reverse
order. -/
@[simp]
theorem symm_comp (e : P.Equiv Q) (f : Q.Equiv S) :
    RootPairing.Equiv.symm P S (RootPairing.Equiv.comp f e) =
      RootPairing.Equiv.comp (RootPairing.Equiv.symm P Q e) (RootPairing.Equiv.symm Q S f) := by
  ext x <;> simp

/-- The action of the automorphism group on root indices is through
{name (full := RootPairing.Hom.indexEquiv)}`indexEquiv`.

Not a {tactic}`simp` lemma: it would rewrite the left-hand side of the {tactic}`simp` lemma
{forward}`RootPairing.Equiv.autCongr_smul_index`, which is stated for the action. -/
theorem smul_index_eq_indexEquiv (g : Aut P) (i : ι) :
    g • i = g.indexEquiv i :=
  (rfl)

noncomputable section Conjugation

/-- *Conjugation by an equivalence of root pairings*, as a group isomorphism of automorphism
groups: an automorphism $`g` of {lean}`P` is carried to $`e \circ g \circ e^{-1}`. -/
def autCongr (e : P.Equiv Q) : Aut P ≃* Aut Q where
  toFun g := .comp e (.comp g (.symm P Q e))
  invFun h := .comp (.symm P Q e) (.comp h e)
  left_inv g := by ext x <;> simp
  right_inv h := by ext x <;> simp
  map_mul' g₁ g₂ := by ext x <;> simp

theorem autCongr_apply (e : P.Equiv Q) (g : Aut P) :
    e.autCongr g = .comp e (.comp g (.symm P Q e)) :=
  (rfl)

theorem autCongr_symm_apply (e : P.Equiv Q) (h : Aut Q) :
    e.autCongr.symm h = .comp (.symm P Q e) (.comp h e) :=
  (rfl)

/-- The weight-space map of a conjugated automorphism is the conjugated weight-space map.

Not a {tactic}`simp` lemma: {name}`RootPairing.Equiv.weightEquiv_apply` rewrites the left-hand side
to the underlying {name (full := RootPairing.Hom.weightMap)}`weightMap`, so the statement is not in
{tactic}`simp`-normal form. The intended interface is {forward}`RootPairing.Equiv.autCongr_smul`,
which is stated for the weight-space action. -/
theorem weightEquiv_autCongr_apply (e : P.Equiv Q) (g : Aut P) (x : M₂) :
    weightEquiv (e.autCongr g) x = e.weightEquiv (g.weightEquiv (e.weightEquiv.symm x)) :=
  (rfl)

/-- The coweight-space map of a conjugated automorphism is the conjugated coweight-space map. Note
that {name}`RootPairing.Equiv.coweightEquiv` is contravariant, so the conjugation runs the other way
round than for weight spaces; applying {lean}`e.coweightEquiv` to both sides turns this into
{lean}`e.coweightEquiv ((e.autCongr g).coweightEquiv y) = g.coweightEquiv (e.coweightEquiv y)`.

Not a {tactic}`simp` lemma, for the same reason as
{name}`RootPairing.Equiv.weightEquiv_autCongr_apply`: {name}`RootPairing.Equiv.coweightEquiv_apply`
rewrites the left-hand side to the underlying
{name (full := RootPairing.Hom.coweightMap)}`coweightMap`. -/
theorem coweightEquiv_autCongr_apply (e : P.Equiv Q) (g : Aut P) (y : N₂) :
    RootPairing.Equiv.coweightEquiv (e.autCongr g) y =
      e.coweightEquiv.symm (g.coweightEquiv (e.coweightEquiv y)) :=
  (rfl)

/-- The index permutation of a conjugated automorphism is the conjugated index permutation. -/
@[simp]
theorem indexEquiv_autCongr_apply (e : P.Equiv Q) (g : Aut P) (i : ι₂) :
    (e.autCongr g).indexEquiv i = e.indexEquiv (g.indexEquiv (e.indexEquiv.symm i)) :=
  (rfl)

/-- Conjugation transports the action on weight vectors along {lean}`e.weightEquiv`.

Not a {tactic}`simp` lemma: {name}`RootPairing.Equiv.weightEquiv_apply` rewrites
{lean}`e.weightEquiv x` in the left-hand side to {lean}`e.toHom.weightMap x`, so the statement is
not in {tactic}`simp`-normal form. -/
theorem autCongr_smul (e : P.Equiv Q) (g : Aut P) (x : M) :
    e.autCongr g • e.weightEquiv x = e.weightEquiv (g • x) := by
  have h : e.autCongr g • e.weightEquiv x = weightEquiv (e.autCongr g) (e.weightEquiv x) := (rfl)
  have h' : g • x = g.weightEquiv x := (rfl)
  rw [h, h', RootPairing.Equiv.weightEquiv_autCongr_apply, LinearEquiv.symm_apply_apply]

/-- Conjugation transports the action on root indices along {lean}`e.indexEquiv`. -/
@[simp]
theorem autCongr_smul_index (e : P.Equiv Q) (g : Aut P) (i : ι) :
    e.autCongr g • e.indexEquiv i = e.indexEquiv (g • i) := by
  rw [RootPairing.Equiv.smul_index_eq_indexEquiv, RootPairing.Equiv.smul_index_eq_indexEquiv,
    RootPairing.Equiv.indexEquiv_autCongr_apply, Equiv.symm_apply_apply]

/-- Conjugation by the identity equivalence is the identity. -/
@[simp]
theorem autCongr_id :
    (RootPairing.Equiv.id P).autCongr = MulEquiv.refl (Aut P) :=
  MulEquiv.ext fun g ↦ by
    -- `RootPairing.Equiv.symm P P` and `RootPairing.Equiv.id P` are the inversion and the unit of
    -- the group `RootPairing.Equiv P P`, so the inverse of the identity is `inv_one`.
    have h : RootPairing.Equiv.symm P P (RootPairing.Equiv.id P) = RootPairing.Equiv.id P := inv_one
    rw [RootPairing.Equiv.autCongr_apply, h,
      RootPairing.Equiv.id_comp, RootPairing.Equiv.comp_id]
    rfl

/-- Conjugation by a composite is the composite of the conjugations. -/
@[simp]
theorem autCongr_comp (e : P.Equiv Q) (f : Q.Equiv S) :
    (RootPairing.Equiv.comp f e).autCongr = e.autCongr.trans f.autCongr :=
  MulEquiv.ext fun g ↦ by
    simp only [RootPairing.Equiv.autCongr_apply, MulEquiv.trans_apply,
      RootPairing.Equiv.symm_comp, RootPairing.Equiv.comp_assoc]

end Conjugation

section Intertwine

/-- When the roots of {lean}`P` span, a homomorphism intertwining {lean}`σ` and {lean}`τ` on root
indices intertwines their weight-space endomorphisms on all of {lean}`M`. -/
theorem _root_.RootPairing.Hom.weightMap_comp_of_indexEquiv [P.IsRootSystem] (f : P.Hom Q)
    {σ : Aut P} {τ : Aut Q}
    (h : ∀ j, f.indexEquiv (σ.indexEquiv j) = τ.indexEquiv (f.indexEquiv j)) :
    f.weightMap ∘ₗ σ.weightMap = τ.weightMap ∘ₗ f.weightMap := by
  refine LinearMap.ext_on_range (IsRootSystem.span_root_eq_top (P := P)) fun j ↦ ?_
  simp only [LinearMap.comp_apply, Hom.root_weightMap_apply P P j σ.toHom,
    Hom.root_weightMap_apply P Q _ f, Hom.root_weightMap_apply Q Q _ τ.toHom, h j]

/-- A homomorphism intertwining the weight-space endomorphisms of {lean}`σ` and {lean}`τ`
intertwines their index permutations. No spanning assumption is needed. -/
theorem _root_.RootPairing.Hom.indexEquiv_apply_of_weightMap_comp (f : P.Hom Q) {σ : Aut P}
    {τ : Aut Q} (hw : f.weightMap ∘ₗ σ.weightMap = τ.weightMap ∘ₗ f.weightMap) (j : ι) :
    f.indexEquiv (σ.indexEquiv j) = τ.indexEquiv (f.indexEquiv j) := by
  apply Q.root.injective
  simpa only [LinearMap.comp_apply, Hom.root_weightMap_apply P P j σ.toHom,
    Hom.root_weightMap_apply P Q _ f, Hom.root_weightMap_apply Q Q _ τ.toHom] using
    LinearMap.congr_fun hw (P.root j)

/-- When the roots of {lean}`P` span, an equivalence intertwining {lean}`σ` and {lean}`τ` on root
indices intertwines their weight-space endomorphisms along {lean}`e.weightEquiv`. -/
theorem weightEquiv_comp_weightMap_of_indexEquiv [P.IsRootSystem] (e : P.Equiv Q)
    {σ : Aut P} {τ : Aut Q}
    (h : ∀ j, e.indexEquiv (σ.indexEquiv j) = τ.indexEquiv (e.indexEquiv j)) :
    e.weightEquiv.toLinearMap ∘ₗ σ.weightMap = τ.weightMap ∘ₗ e.weightEquiv.toLinearMap :=
  (LinearMap.ext e.weightEquiv_apply : e.weightEquiv.toLinearMap = e.toHom.weightMap) ▸
    e.toHom.weightMap_comp_of_indexEquiv h

/-- An equivalence intertwining the weight-space endomorphisms of {lean}`σ` and {lean}`τ` along
{lean}`e.weightEquiv` intertwines their index permutations. No spanning assumption is needed. -/
theorem indexEquiv_apply_of_weightEquiv_comp_weightMap (e : P.Equiv Q) {σ : Aut P} {τ : Aut Q}
    (hw : e.weightEquiv.toLinearMap ∘ₗ σ.weightMap = τ.weightMap ∘ₗ e.weightEquiv.toLinearMap)
    (j : ι) : e.indexEquiv (σ.indexEquiv j) = τ.indexEquiv (e.indexEquiv j) :=
  e.toHom.indexEquiv_apply_of_weightMap_comp
    ((LinearMap.ext e.weightEquiv_apply : e.weightEquiv.toLinearMap = e.toHom.weightMap) ▸ hw) j

/-- An automorphism commuting with {lean}`σ` commutes with it on root indices. -/
theorem indexEquiv_comm_of_commute {g σ : Aut P} (h : Commute g σ) (j : ι) :
    g.indexEquiv (σ.indexEquiv j) = σ.indexEquiv (g.indexEquiv j) :=
  congrArg (fun k : Aut P ↦ k.indexEquiv j) h.eq

/-- An automorphism commuting with {lean}`σ` intertwines the weight-space endomorphism of {lean}`σ`
with itself. -/
theorem weightEquiv_comp_weightMap_of_commute {g σ : Aut P} (h : Commute g σ) :
    g.weightEquiv.toLinearMap ∘ₗ σ.weightMap = σ.weightMap ∘ₗ g.weightEquiv.toLinearMap :=
  LinearMap.ext fun x ↦ by
    simpa using congrArg (fun k : Aut P ↦ k.weightEquiv x) h.eq

end Intertwine

section Pow

/-- The index permutation of a power of an automorphism is the power of its index permutation. -/
@[simp]
theorem indexEquiv_pow (σ : Aut P) (n : ℕ) : (σ ^ n).indexEquiv = σ.indexEquiv ^ n := by
  rw [← indexHom_apply, map_pow, indexHom_apply]

/-- The weight map of a product of automorphisms is the composite of their weight maps.

Not a {tactic}`simp` lemma: {name}`RootPairing.Equiv.mul_eq_comp` rewrites its left-hand side. -/
theorem weightMap_mul_apply (σ τ : Aut P) (x : M) :
    (σ * τ).toHom.weightMap x = σ.toHom.weightMap (τ.toHom.weightMap x) := by
  simp only [mul_eq_comp, toHom_comp, Hom.comp_weightMap_apply]

/-- The weight map of a power of an automorphism is the power of its weight map. -/
@[simp]
theorem weightMap_pow (σ : Aut P) (n : ℕ) : (σ ^ n).toHom.weightMap = σ.toHom.weightMap ^ n := by
  induction n with
  | zero => simp only [pow_zero, toHom_one, Hom.weightMap_one, Module.End.one_eq_id]
  | succ n ih => ext x; rw [pow_succ, weightMap_mul_apply, ih, pow_succ, mul_apply_eq_comp]

end Pow

section Mk'

variable [IsDomain R] [CharZero R] [Finite ι₂] [P.IsRootSystem] [Q.IsRootSystem]
  (f : M ≃ₗ[R] M₂) (e : ι ≃ ι₂) (hf : ∀ i, f (P.root i) = Q.root (e i))

/-- The equivalence built by {name}`RootPairing.Equiv.mk'` acts on weights by the given linear
equivalence. -/
@[simp]
theorem weightMap_mk'_apply (x : M) : (mk' P Q f e hf).weightMap x = f x :=
  rfl

/-- The equivalence built by {name}`RootPairing.Equiv.mk'` acts on root indices by the given
bijection. -/
@[simp]
theorem indexEquiv_mk' : (mk' P Q f e hf).indexEquiv = e :=
  rfl

end Mk'

end RootPairing.Equiv

namespace RootPairing
section MapDual

variable {ι ι₂ R M N M₂ : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] [AddCommGroup M₂] [Module R M₂]
  (P : RootPairing ι R M N) (e : ι ≃ ι₂) (f : M ≃ₗ[R] M₂)

/-- Transport a root pairing along $`e : \iota \simeq \iota_2` and {lean}`f : M ≃ₗ[R] M₂` onto
{lean}`M₂` paired with its linear dual {lean}`Module.Dual R M₂` by evaluation. -/
noncomputable def mapDual : RootPairing ι₂ R M₂ (Module.Dual R M₂) :=
  P.map e f (P.flip.toPerfPair.trans f.symm.dualMap)

instance [P.IsRootSystem] : (P.mapDual e f).IsRootSystem :=
  inferInstanceAs (P.map e f (P.flip.toPerfPair.trans f.symm.dualMap)).IsRootSystem

@[simp] theorem mapDual_toLinearMap : (P.mapDual e f).toLinearMap = Module.Dual.eval R M₂ := by
  ext x φ; simp [mapDual, RootPairing.map]
theorem mapDual_toLinearMap_apply (x : M₂) (φ : Module.Dual R M₂) :
    (P.mapDual e f).toLinearMap x φ = φ x := by simp
@[simp] theorem mapDual_root_apply (i : ι₂) :
    (P.mapDual e f).root i = f (P.root (e.symm i)) := by rfl
@[simp] theorem mapDual_coroot (i : ι₂) :
    (P.mapDual e f).coroot i = (P.coroot' (e.symm i)).comp f.symm.toLinearMap := by
  ext x; simp [mapDual, RootPairing.map, coroot']
theorem mapDual_coroot_apply (i : ι₂) (x : M₂) :
    (P.mapDual e f).coroot i x = P.coroot' (e.symm i) (f.symm x) := by simp

/-- The canonical equivalence of root pairings from {lean}`P` to {lean}`P.mapDual e f`. -/
noncomputable def equivMapDual : P.Equiv (P.mapDual e f) where
  weightMap := f.toLinearMap
  coweightMap := (P.flip.toPerfPair.trans f.symm.dualMap).symm.toLinearMap
  indexEquiv := e
  weight_coweight_transpose := by ext φ x; simp
  root_weightMap := by ext i; simp
  coroot_coweightMap := by
    ext i; exact P.flip.toPerfPair.injective (LinearMap.ext fun y ↦ by simp [coroot'])
  bijective_weightMap := f.bijective
  bijective_coweightMap := (P.flip.toPerfPair.trans f.symm.dualMap).symm.bijective

@[simp] theorem equivMapDual_weightMap : (P.equivMapDual e f).weightMap = f.toLinearMap := by rfl
@[simp] theorem equivMapDual_weightEquiv : (P.equivMapDual e f).weightEquiv = f :=
  LinearEquiv.ext fun _ ↦ rfl
@[simp] theorem equivMapDual_coweightMap : (P.equivMapDual e f).coweightMap =
    (P.flip.toPerfPair.trans f.symm.dualMap).symm.toLinearMap := by rfl
@[simp] theorem equivMapDual_indexEquiv : (P.equivMapDual e f).indexEquiv = e := by rfl

end MapDual
end RootPairing
