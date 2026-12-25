/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.AInfinity.Module.Right.Hom.Ungraded.ConeHom
public import TauCeti.LowDimTopology.Bordered.TypeA.BoxTypeDA
import TauCeti.Algebra.Homology.AInfinity.Module.Right.Hom.Ungraded.TwistedDifferential
import TauCeti.LinearAlgebra.Pi.Prod
import scripts.DocRoles

set_option doc.verso true

/-!
# Homotopy invariance of $`M \boxtimes P` in the type $`A` module

Let $`P = {}^B P_A` be a type $`\mathit{DA}` bimodule ({name}`TauCeti.TypeDAStructure`) with
generators $`Y`, over a ring of characteristic two. For an $`A_\infty` right module $`M` over $`B`
whose operations vanish from some arity on, the box tensor product $`M \boxtimes P` is the
$`A_\infty` module over $`A` on the row vectors $`Y \to M` of
{module}`TauCeti.LowDimTopology.Bordered.TypeA.BoxTypeDA`
({name}`TauCeti.TypeDAStructure.typeABoxModule`). This file shows that it is a functor of $`M`, and
that it carries homotopy equivalences of type $`A` modules to homotopy equivalences of type $`A`
modules.

* *Morphisms.* A morphism $`f` of $`A_\infty` modules from $`M` to $`M'` whose components vanish
  from some arity on induces the morphism $`f \boxtimes P` from $`M \boxtimes P` to
  $`M' \boxtimes P` ({forward}`TauCeti.TypeDAStructure.typeABoxHom`). Its component
  $`(f \boxtimes P)_{n+1}(\psi, a_1, \ldots, a_n)` sums, over the cuts of $`a_1, \ldots, a_n` into
  $`k` consecutive, possibly empty, blocks, the component $`f_{k+1}` of the matrix morphism on
  $`\psi` and the coefficient matrices $`\delta` of the blocks
  ({forward}`TauCeti.TypeDAStructure.typeABoxMapOfHom_apply_eq_sum`), as the operations of
  $`M \boxtimes P` do with the operations of $`M`. These components are the off-diagonal components
  of the operations of $`C \boxtimes P`, where $`C` is the mapping cone of $`f`
  ({name}`TauCeti.UngradedAInfinityRightModuleHom.cone`): on row vectors with values in
  $`M \times M'` those operations are block triangular
  ({forward}`TauCeti.TypeDAStructure.typeABoxAct_cone_apply`), and since $`C \boxtimes P` is an
  $`A_\infty` module, its off-diagonal components form a morphism
  ({name}`TauCeti.UngradedAInfinityRightModuleHom.ofCone`).
* *Functoriality.* The identity induces the identity
  ({forward}`TauCeti.TypeDAStructure.typeABoxHom_id`), sums induce sums
  ({forward}`TauCeti.TypeDAStructure.typeABoxHom_add`), and composites induce composites
  ({forward}`TauCeti.TypeDAStructure.typeABoxHom_comp`). For composites, the operations of
  $`M \boxtimes P` with inputs $`a_1, \ldots, a_n` are the component at $`n` of a differential
  twisted by the block matrix of $`a_1, \ldots, a_n`, whose components at the intermediate points
  $`j` are the operations on the first $`j` inputs
  ({name}`TauCeti.TypeDAStructure.twistedDifferential_blockMatrix_single_zero_apply`, and
  {name}`TauCeti.TypeDAStructure.twistedDifferential_blockMatrix_single_apply_last` for the
  operations from $`j` on). So the component of $`(g \boxtimes P) \circ (f \boxtimes P)` with $`n`
  inputs is the composite of the maps induced by $`f` and $`g` along that block matrix, which is the
  map induced by $`g \circ f`
  ({name}`TauCeti.UngradedAInfinityRightModuleHom.snd_twistedDifferential_cone_comp`); this
  composition law uses no structure equation of the block matrix, whose curvature does not vanish.
* *Homotopies.* A homotopy $`H` between $`f` and $`g` whose components vanish from some arity on is
  a morphism $`(\operatorname{id}, H)` from $`M` into the mapping cone of $`f + g`
  ({name}`TauCeti.UngradedAInfinityRightModuleHom.Homotopy.toConeHom`). The morphism it induces
  lands in the box tensor product of $`P` with that cone, which is block triangular with
  off-diagonal part $`(f + g) \boxtimes P = f \boxtimes P + g \boxtimes P`, and its first components
  are those of $`id \boxtimes P = id`. So its second components form a homotopy $`H \boxtimes P`
  between $`f \boxtimes P` and $`g \boxtimes P`
  ({forward}`TauCeti.TypeDAStructure.typeABoxHomotopy`,
  {name}`TauCeti.UngradedAInfinityRightModuleHom.Homotopy.ofConeHom`).
* *Homotopy invariance.* For morphisms $`f` from $`M` to $`M'` and $`g` from $`M'` to $`M` and a
  homotopy between $`g \circ f` and the identity, all with components vanishing from some arity on,
  $`(g \boxtimes P) \circ (f \boxtimes P)` is homotopic to the identity of $`M \boxtimes P`
  ({forward}`TauCeti.TypeDAStructure.typeABoxHomotopyId`). With the same statement for $`f \circ g`,
  a homotopy equivalence of bounded type $`A` modules, given by bounded morphisms and homotopies,
  induces a homotopy equivalence $`M \boxtimes P \simeq M' \boxtimes P` of type $`A` modules over
  $`A`.

## Main definitions

* {forward}`TauCeti.TypeDAStructure.typeABoxMapOfHom`: the components of $`f \boxtimes P`.
* {forward}`TauCeti.TypeDAStructure.typeABoxHom`: the morphism $`f \boxtimes P` from
  $`M \boxtimes P` to $`M' \boxtimes P`.
* {forward}`TauCeti.TypeDAStructure.typeABoxHomotopy`: the homotopy $`H \boxtimes P` between
  $`f \boxtimes P` and $`g \boxtimes P`.
* {forward}`TauCeti.TypeDAStructure.typeABoxHomotopyId`: the homotopy between
  $`(g \boxtimes P) \circ (f \boxtimes P)` and the identity induced by a homotopy between
  $`g \circ f` and the identity.

## Main results

* {forward}`TauCeti.TypeDAStructure.typeABoxMapOfHom_apply_eq_sum`: the components of
  $`f \boxtimes P` as sums over cuts and paths of generators.
* {forward}`TauCeti.TypeDAStructure.typeABoxAct_cone_apply`: the operations of the box tensor
  product with a mapping cone are block triangular.
* {forward}`TauCeti.TypeDAStructure.typeABoxHom_id`,
  {forward}`TauCeti.TypeDAStructure.typeABoxHom_add` and
  {forward}`TauCeti.TypeDAStructure.typeABoxHom_comp`: functoriality in morphisms of type $`A`
  modules.
* {forward}`TauCeti.TypeDAStructure.typeABoxHomotopy_map_apply_eq_sum`: the components of
  $`H \boxtimes P` as sums over cuts and paths of generators.

## References

* R. Lipshitz, P. S. Ozsváth and D. P. Thurston, _Bimodules in bordered Heegaard Floer homology_,
  Geom. Topol. *19* (2015), 525–724, [arXiv:1003.0598](https://arxiv.org/abs/1003.0598), §2.3 (box
  tensor products of type $`A` modules with type $`\mathit{DA}` bimodules, their functoriality and
  homotopy invariance).
-/

public section

open Finset

namespace TauCeti

open UngradedAInfinityRightModuleHom

namespace TypeDAStructure

variable {R A B : Type*} [CommRing R] [Ring A] [Algebra R A] [Ring B] [Algebra R B]
  {dA : A →ₗ[R] A} {dB : B →ₗ[R] B} {S : Type*} {ιB : S → B} {Y : Type*} [Fintype Y]
  [DecidableEq Y] (P : TypeDAStructure dA dB ιB Y) {M M' M'' : Type*} [AddCommGroup M]
  [Module R M] [AddCommGroup M'] [Module R M'] [AddCommGroup M''] [Module R M'']
  {Mm : UngradedAInfinityRightModule dB M} {Mm' : UngradedAInfinityRightModule dB M'}
  {Mm'' : UngradedAInfinityRightModule dB M''}

/-! ### The components of $`f \boxtimes P` -/

/-- The *components of $`f \boxtimes P`*, for a morphism {lean}`f` of $`A_\infty` modules from
{lean}`M` to {lean}`M'`: the {lean}`M'`-components of the operations of the box tensor product of
{lean}`P` with the mapping cone of {lean}`f`, on row vectors with values in {lean}`M`. When the
modules and the morphism are bounded, the component $`(f \boxtimes P)_{n+1}(\psi, a_1, \ldots, a_n)`
sums, over the cuts of $`a_1, \ldots, a_n` into consecutive, possibly empty, blocks, the components
of {lean}`f` on $`\psi` and the coefficient matrices of the blocks
({forward}`TauCeti.TypeDAStructure.typeABoxMapOfHom_apply_eq_sum`). -/
noncomputable def typeABoxMapOfHom (f : UngradedAInfinityRightModuleHom Mm Mm') (n : ℕ) :
    MultilinearMap (RingHom.id R) (fun _ : Fin n => A) ((Y → M) →ₗ[R] Y → M') where
  toFun a := (LinearMap.snd R M M').compLeft Y ∘ₗ P.typeABoxAct f.cone n a ∘ₗ
    (LinearMap.inl R M M').compLeft Y
  map_update_add' := by
    intro inst a i u v
    obtain rfl : inst = instDecidableEqFin n := Subsingleton.elim _ _
    ext ψ y
    simp [MultilinearMap.map_update_add]
  map_update_smul' := by
    intro inst a i c u
    obtain rfl : inst = instDecidableEqFin n := Subsingleton.elim _ _
    ext ψ y
    simp [MultilinearMap.map_update_smul]

theorem typeABoxMapOfHom_apply (f : UngradedAInfinityRightModuleHom Mm Mm') (n : ℕ)
    (a : Fin n → A) (ψ : Y → M) (y : Y) :
    P.typeABoxMapOfHom f n a ψ y = (P.typeABoxAct f.cone n a (fun y => (ψ y, 0)) y).2 :=
  (rfl)

/-- *The components of $`f \boxtimes P` as sums over cuts and paths.* If the operations of the
mapping cone of {lean}`f` vanish from arity {lean}`K` on,
$`(f \boxtimes P)_{n+1}(\psi, a_1, \ldots, a_n)` has {lean}`y`-component the sum, over the lengths
$`k < K`, the paths $`0 = x_0 \to \cdots \to x_k = n` cutting $`a_1, \ldots, a_n` into blocks and
the paths $`w_0 \to \cdots \to w_k = y` of generators of {lean}`P`, of
$`f_{k+1}(\psi w_0, \delta x_0 x_1 w_0 w_1, \ldots)`, the entries of the block matrix along the two
paths. -/
theorem typeABoxMapOfHom_apply_eq_sum (f : UngradedAInfinityRightModuleHom Mm Mm') {K : ℕ}
    (hK : ∀ k, K ≤ k → f.cone.act k = 0) (n : ℕ) (a : Fin n → A) (ψ : Y → M) (y : Y) :
    P.typeABoxMapOfHom f n a ψ y = ∑ k ∈ range K, ∑ x : Fin (k + 1) → Fin (n + 1),
      if x 0 = 0 ∧ x (Fin.last k) = Fin.last n then ∑ w : Fin (k + 1) → Y,
        if w (Fin.last k) = y then
          f.map k (fun t => P.blockMatrix a (x t.castSucc) (x t.succ) (w t.castSucc) (w t.succ))
            (ψ (w 0))
        else 0
      else 0 := by
  rw [typeABoxMapOfHom_apply, P.typeABoxAct_apply f.cone hK, Finset.sum_apply, Prod.snd_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [Finset.sum_apply, Prod.snd_sum]
  refine sum_congr rfl fun x _ => ?_
  split_ifs
  · rw [UngradedAInfinityRightModule.matrix_act, f.snd_matrixAct_cone_apply_inl]
  · rfl

/-- *The box tensor product with a mapping cone is block triangular.* If the operations of {lean}`M`
and {lean}`M'` and the components of {lean}`f` vanish from arity {lean}`K` on, then on a row vector
{lean}`ψ` with values in $`M \times M'` the operations of the box tensor product of {lean}`P` with
the mapping cone of {lean}`f` are those of $`M \boxtimes P` on the first components, and on the
second components those of $`M' \boxtimes P` plus the components of $`f \boxtimes P` on the first
components. -/
theorem typeABoxAct_cone_apply (f : UngradedAInfinityRightModuleHom Mm Mm') {K : ℕ}
    (hM : ∀ k, K ≤ k → Mm.act k = 0) (hM' : ∀ k, K ≤ k → Mm'.act k = 0)
    (hf : ∀ k, K ≤ k → f.map k = 0) (n : ℕ) (a : Fin n → A) (ψ : Y → M × M') (y : Y) :
    P.typeABoxAct f.cone n a ψ y =
      (P.typeABoxAct Mm n a (fun y => (ψ y).1) y,
        P.typeABoxAct Mm' n a (fun y => (ψ y).2) y +
          P.typeABoxMapOfHom f n a (fun y => (ψ y).1) y) := by
  have hC (k : ℕ) (hk : K ≤ k) : f.cone.act k = 0 :=
    f.cone_act_eq_zero (hM k hk) (hM' k hk) (hf k hk)
  -- The first projection and the second inclusion intertwine the cone with `M` and `M'`.
  have hfst := P.typeABoxAct_comp_apply f.cone Mm (LinearMap.fst R M M')
    (fun n a p => by simp) hC hM n a ψ y
  have hinr := P.typeABoxAct_comp_apply Mm' f.cone (LinearMap.inr R M M')
    (fun n a m => by simp) hM' hC n a (fun y => (ψ y).2) y
  have hsplit : P.typeABoxAct f.cone n a ψ y =
      P.typeABoxAct f.cone n a (fun y => ((ψ y).1, 0)) y +
        P.typeABoxAct f.cone n a (fun y => (0, (ψ y).2)) y := by
    have hψ : ψ = (fun y => ((ψ y).1, 0)) + fun y => (0, (ψ y).2) := funext fun y => by simp
    conv_lhs => rw [hψ]
    rw [map_add, Pi.add_apply]
  refine Prod.ext hfst.symm ?_
  rw [hsplit, Prod.snd_add, ← typeABoxMapOfHom_apply]
  simp only [LinearMap.inr_apply] at hinr
  rw [hinr, add_comm]

/-! ### The morphism $`f \boxtimes P` -/

/-- The operations of the box tensor product of {lean}`P` with the mapping cone of a bounded
morphism of bounded modules are block triangular, with off-diagonal components those of
$`f \boxtimes P`. -/
private theorem typeABoxAct_cone_eq (f : UngradedAInfinityRightModuleHom Mm Mm')
    (hM : ∃ K, ∀ k, K ≤ k → Mm.act k = 0) (hM' : ∃ K, ∀ k, K ≤ k → Mm'.act k = 0)
    (hf : ∃ K, ∀ k, K ≤ k → f.map k = 0) (n : ℕ) (a : Fin n → A) (ψ : Y → M × M') :
    P.typeABoxAct f.cone n a ψ = fun y =>
      (P.typeABoxAct Mm n a (fun y => (ψ y).1) y,
        P.typeABoxAct Mm' n a (fun y => (ψ y).2) y +
          P.typeABoxMapOfHom f n a (fun y => (ψ y).1) y) := by
  obtain ⟨K, hK⟩ := hM
  obtain ⟨K', hK'⟩ := hM'
  obtain ⟨L, hL⟩ := hf
  exact funext <| P.typeABoxAct_cone_apply f (K := K + K' + L) (fun k hk => hK k (by omega))
    (fun k hk => hK' k (by omega)) (fun k hk => hL k (by omega)) n a ψ

/-- *The morphism $`f \boxtimes P` of box tensor products.* Over a ring of characteristic two, a
morphism {lean}`f` of $`A_\infty` modules from {lean}`M` to {lean}`M'` whose components vanish from
some arity on, between modules whose operations do, induces a morphism of $`A_\infty` modules over
{lean}`A` from $`M \boxtimes P` to $`M' \boxtimes P`, with components
{name}`TauCeti.TypeDAStructure.typeABoxMapOfHom`. -/
noncomputable def typeABoxHom [CharP R 2] (f : UngradedAInfinityRightModuleHom Mm Mm')
    (hM : ∃ K, ∀ k, K ≤ k → Mm.act k = 0) (hM' : ∃ K, ∀ k, K ≤ k → Mm'.act k = 0)
    (hf : ∃ K, ∀ k, K ≤ k → f.map k = 0) :
    UngradedAInfinityRightModuleHom (P.typeABoxModule Mm hM) (P.typeABoxModule Mm' hM') :=
  ofCone (P.typeABoxModule f.cone (exists_forall_ge_cone_act_eq_zero hM hM' hf))
    (LinearEquiv.arrowProdEquivProdArrow R (fun _ : Y => M) (fun _ : Y => M'))
    (P.typeABoxMapOfHom f) fun n a ψ => by
      simp only [typeABoxModule_act, LinearEquiv.arrowProdEquivProdArrow_apply,
        P.typeABoxAct_cone_eq f hM hM' hf]
      -- The two sides are the same pair of row vectors, up to eta.
      rfl

@[simp]
theorem typeABoxHom_map [CharP R 2] (f : UngradedAInfinityRightModuleHom Mm Mm')
    (hM : ∃ K, ∀ k, K ≤ k → Mm.act k = 0) (hM' : ∃ K, ∀ k, K ≤ k → Mm'.act k = 0)
    (hf : ∃ K, ∀ k, K ≤ k → f.map k = 0) :
    (P.typeABoxHom f hM hM' hf).map = P.typeABoxMapOfHom f :=
  ofCone_map ..

/-! ### Functoriality -/

/-- *The identity induces the identity.* The components of $`id \boxtimes P` are those of the
identity of $`M \boxtimes P`. -/
theorem typeABoxMapOfHom_id [CharP R 2] (hM : ∃ K, ∀ k, K ≤ k → Mm.act k = 0) (n : ℕ) :
    P.typeABoxMapOfHom (UngradedAInfinityRightModuleHom.id Mm) n =
      (UngradedAInfinityRightModuleHom.id (P.typeABoxModule Mm hM)).map n := by
  -- Only the cut of no inputs into no block contributes, since the components of the identity
  -- with inputs vanish; this cut exists only for `n = 0`, where it gives `ψ`.
  obtain ⟨K, hK⟩ := hM
  have hC (k : ℕ) (hk : K + 1 ≤ k) : (UngradedAInfinityRightModuleHom.id Mm).cone.act k = 0 :=
    cone_act_eq_zero _ (hK k (by omega)) (hK k (by omega)) (id_map_eq_zero (by omega))
  refine MultilinearMap.ext fun a => LinearMap.ext fun ψ => funext fun y => ?_
  rw [P.typeABoxMapOfHom_apply_eq_sum _ hC, sum_range_succ', sum_eq_zero fun k _ => ?_, zero_add]
  · -- The cut into no block: `x` is constant, so it goes from `0` to `n` only when `n = 0`.
    have hw : ∑ w : Fin 1 → Y, (if w (Fin.last 0) = y then ψ (w 0) else 0) = ψ y := by
      rw [← (Equiv.funUnique (Fin 1) Y).symm.sum_comp]
      simp
    cases n with
    | zero => simpa using hw
    | succ n =>
      rw [id_map_add_one, _root_.zero_apply, LinearMap.zero_apply, Pi.zero_apply]
      refine sum_eq_zero fun x _ => ite_eq_right_iff.mpr fun hx => ?_
      have h0 : Fin.last (n + 1) = 0 := hx.2.symm.trans hx.1
      exact absurd (congrArg Fin.val h0) (by simp)
  · -- The components of the identity with inputs vanish.
    simp

/-- *The identity morphism induces the identity morphism* of $`M \boxtimes P`. -/
@[simp]
theorem typeABoxHom_id [CharP R 2] (hM : ∃ K, ∀ k, K ≤ k → Mm.act k = 0)
    (hid : ∃ K, ∀ k, K ≤ k → (UngradedAInfinityRightModuleHom.id Mm).map k = 0) :
    P.typeABoxHom (UngradedAInfinityRightModuleHom.id Mm) hM hM hid =
      UngradedAInfinityRightModuleHom.id (P.typeABoxModule Mm hM) :=
  UngradedAInfinityRightModuleHom.ext <| funext fun n => by
    rw [typeABoxHom_map, typeABoxMapOfHom_id P hM]

/-- *Sums induce sums*: the components of $`(f + g) \boxtimes P` are the sums of those of
$`f \boxtimes P` and $`g \boxtimes P`, when the operations of {lean}`M` and {lean}`M'` and the
components of {lean}`f` and {lean}`g` vanish from some arity on. -/
theorem typeABoxMapOfHom_add (f g : UngradedAInfinityRightModuleHom Mm Mm')
    (hM : ∃ K, ∀ k, K ≤ k → Mm.act k = 0) (hM' : ∃ K, ∀ k, K ≤ k → Mm'.act k = 0)
    (hf : ∃ K, ∀ k, K ≤ k → f.map k = 0) (hg : ∃ K, ∀ k, K ≤ k → g.map k = 0) (n : ℕ) :
    P.typeABoxMapOfHom (f + g) n = P.typeABoxMapOfHom f n + P.typeABoxMapOfHom g n := by
  obtain ⟨K₁, hK₁⟩ :=
    exists_forall_ge_cone_act_eq_zero hM hM' (exists_forall_ge_add_map_eq_zero hf hg)
  obtain ⟨K₂, hK₂⟩ := exists_forall_ge_cone_act_eq_zero hM hM' hf
  obtain ⟨K₃, hK₃⟩ := exists_forall_ge_cone_act_eq_zero hM hM' hg
  refine MultilinearMap.ext fun a => LinearMap.ext fun ψ => funext fun y => ?_
  rw [_root_.add_apply, LinearMap.add_apply, Pi.add_apply,
    P.typeABoxMapOfHom_apply_eq_sum _ (K := K₁ + K₂ + K₃) fun k hk => hK₁ k (by omega),
    P.typeABoxMapOfHom_apply_eq_sum f (K := K₁ + K₂ + K₃) fun k hk => hK₂ k (by omega),
    P.typeABoxMapOfHom_apply_eq_sum g (K := K₁ + K₂ + K₃) fun k hk => hK₃ k (by omega),
    ← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  split_ifs
  · rw [← sum_add_distrib]
    refine sum_congr rfl fun w _ => ?_
    split_ifs <;> simp
  · rw [add_zero]

/-- *Sums of morphisms induce sums of morphisms* of box tensor products. -/
theorem typeABoxHom_add [CharP R 2] (f g : UngradedAInfinityRightModuleHom Mm Mm')
    (hM : ∃ K, ∀ k, K ≤ k → Mm.act k = 0) (hM' : ∃ K, ∀ k, K ≤ k → Mm'.act k = 0)
    (hf : ∃ K, ∀ k, K ≤ k → f.map k = 0) (hg : ∃ K, ∀ k, K ≤ k → g.map k = 0)
    (hfg : ∃ K, ∀ k, K ≤ k → (f + g).map k = 0) :
    P.typeABoxHom (f + g) hM hM' hfg = P.typeABoxHom f hM hM' hf + P.typeABoxHom g hM hM' hg :=
  UngradedAInfinityRightModuleHom.ext <| funext fun n => by
    rw [add_map, typeABoxHom_map, typeABoxHom_map, typeABoxHom_map,
      P.typeABoxMapOfHom_add f g hM hM' hf hg n]

/-- The operations of the matrix module over the generators of {lean}`P` and $`0, \ldots, n` of the
mapping cone of {lean}`h`, along the block matrix of $`a_1, \ldots, a_n`, vanish with those of the
mapping cone. -/
private theorem matrixAct_cone_blockMatrix_eq_zero (h : UngradedAInfinityRightModuleHom Mm Mm')
    {L : ℕ} (hL : ∀ k, L ≤ k → h.cone.act k = 0) {n : ℕ} (a : Fin n → A) {k : ℕ} (hk : L ≤ k) :
    (h.cone.matrixAct (Y × Fin (n + 1)) k fun _ => Matrix.of fun p q =>
      P.blockMatrix a p.2 q.2 p.1 q.1) = 0 := by
  rw [h.cone.matrixAct_eq_zero_of_act_eq_zero _ (hL k hk), _root_.zero_apply]

/-- *Composites induce composites.* For bounded morphisms {lean}`f` from {lean}`M` to {lean}`M'` and
{lean}`g` from {lean}`M'` to {lean}`M''` of bounded modules,
$`(g \circ f) \boxtimes P = (g \boxtimes P) \circ (f \boxtimes P)`. -/
theorem typeABoxHom_comp [CharP R 2] (g : UngradedAInfinityRightModuleHom Mm' Mm'')
    (f : UngradedAInfinityRightModuleHom Mm Mm') (hM : ∃ K, ∀ k, K ≤ k → Mm.act k = 0)
    (hM' : ∃ K, ∀ k, K ≤ k → Mm'.act k = 0) (hM'' : ∃ K, ∀ k, K ≤ k → Mm''.act k = 0)
    (hf : ∃ K, ∀ k, K ≤ k → f.map k = 0) (hg : ∃ K, ∀ k, K ≤ k → g.map k = 0)
    (hgf : ∃ K, ∀ k, K ≤ k → (g.comp f).map k = 0) :
    P.typeABoxHom (g.comp f) hM hM'' hgf =
      (P.typeABoxHom g hM' hM'' hg).comp (P.typeABoxHom f hM hM' hf) := by
  obtain ⟨Kf, hKf⟩ := exists_forall_ge_cone_act_eq_zero hM hM' hf
  obtain ⟨Kg, hKg⟩ := exists_forall_ge_cone_act_eq_zero hM' hM'' hg
  obtain ⟨Kgf, hKgf⟩ := exists_forall_ge_cone_act_eq_zero hM hM'' hgf
  -- The component of the composite with inputs `a₁, …, aₙ` passes through `j` along the paths of
  -- the block matrix of `a₁, …, aₙ`, so it is the composite of the maps induced by `f` and `g`
  -- along that block matrix, which is the map induced by `g ∘ f`.
  refine UngradedAInfinityRightModuleHom.ext <| funext fun n => MultilinearMap.ext fun a =>
    LinearMap.ext fun ψ => funext fun y => ?_
  rw [comp_map_apply, typeABoxHom_map, typeABoxHom_map, typeABoxHom_map, Finset.sum_apply,
    typeABoxMapOfHom_apply, P.typeABoxAct_apply_eq_twistedDifferential _ hKgf]
  -- The components of `f ⊠ P` end at the intermediate point `j`, those of `g ⊠ P` start there.
  simp only [typeABoxMapOfHom_apply,
    ← P.twistedDifferential_blockMatrix_single_zero_apply _ hKf,
    ← P.twistedDifferential_blockMatrix_single_apply_last _ hKg]
  rw [← Prod.snd_sum, ← Finset.sum_apply, ← Finset.sum_apply, ← map_sum, Finset.univ_sum_single]
  -- Read the iterated matrix modules as matrix modules over `Y × {0, …, n}`, and the row vectors
  -- supported at `0` with values in `M × {0}` through their first components.
  simp only [UngradedAInfinityRightModule.twistedDifferential_matrix_matrix_apply,
    Pi.single_op (fun _ (ψ : Y → M) y => (ψ y, (0 : M'))) (fun _ => rfl),
    Pi.single_op (fun _ (ψ : Y → M) y => (ψ y, (0 : M''))) (fun _ => rfl), Prod.mk.eta]
  exact snd_twistedDifferential_cone_comp (K := Kf + Kg + Kgf) _ g f
    (fun k hk => P.matrixAct_cone_blockMatrix_eq_zero f hKf a (by omega))
    (fun k hk => P.matrixAct_cone_blockMatrix_eq_zero g hKg a (by omega))
    (fun k hk => P.matrixAct_cone_blockMatrix_eq_zero _ hKgf a (by omega)) _ _

/-! ### Homotopies -/

section Homotopy

variable [CharP R 2] {f g : UngradedAInfinityRightModuleHom Mm Mm'}

/-- If the operations of {lean}`M` and {lean}`M'` and the components of {lean}`f`, {lean}`g` and
{lean}`H` vanish from arity {lean}`K` on, the operations of the mapping cone of the morphism
$`(\operatorname{id}, H)` into the mapping cone of $`f + g` vanish from arity $`K + 1` on. -/
private theorem toConeHom_cone_act_eq_zero (H : Homotopy f g) {K : ℕ}
    (hM : ∀ k, K ≤ k → Mm.act k = 0) (hM' : ∀ k, K ≤ k → Mm'.act k = 0)
    (hf : ∀ k, K ≤ k → f.map k = 0) (hg : ∀ k, K ≤ k → g.map k = 0)
    (hH : ∀ k, K ≤ k → H.map k = 0) (k : ℕ) (hk : K + 1 ≤ k) : H.toConeHom.cone.act k = 0 :=
  cone_act_eq_zero _ (hM k (by omega))
    (cone_act_eq_zero _ (hM k (by omega)) (hM' k (by omega))
      (add_map_eq_zero (hf k (by omega)) (hg k (by omega))))
    (H.toConeHom_map_eq_zero (by omega) (hH k (by omega)))

/-- The first components of the map induced by the morphism $`(\operatorname{id}, H)` into the
mapping cone of $`f + g` are those of the map induced by the identity. -/
private theorem fst_typeABoxMapOfHom_toConeHom (H : Homotopy f g)
    (hM : ∃ K, ∀ k, K ≤ k → Mm.act k = 0) (hM' : ∃ K, ∀ k, K ≤ k → Mm'.act k = 0)
    (hf : ∃ K, ∀ k, K ≤ k → f.map k = 0) (hg : ∃ K, ∀ k, K ≤ k → g.map k = 0)
    (hH : ∃ K, ∀ k, K ≤ k → H.map k = 0) (n : ℕ) (a : Fin n → A) (ψ : Y → M) (y : Y) :
    (P.typeABoxMapOfHom H.toConeHom n a ψ y).1 =
      P.typeABoxMapOfHom (UngradedAInfinityRightModuleHom.id Mm) n a ψ y := by
  obtain ⟨K₁, hK₁⟩ := hM
  obtain ⟨K₂, hK₂⟩ := hM'
  obtain ⟨K₃, hK₃⟩ := hf
  obtain ⟨K₄, hK₄⟩ := hg
  obtain ⟨K₅, hK₅⟩ := hH
  rw [P.typeABoxMapOfHom_apply_eq_sum _ (toConeHom_cone_act_eq_zero H
      (K := K₁ + K₂ + K₃ + K₄ + K₅) (fun k hk => hK₁ k (by omega)) (fun k hk => hK₂ k (by omega))
      (fun k hk => hK₃ k (by omega)) (fun k hk => hK₄ k (by omega)) (fun k hk => hK₅ k (by omega))),
    P.typeABoxMapOfHom_apply_eq_sum _ (K := K₁ + K₂ + K₃ + K₄ + K₅ + 1) fun k hk =>
      cone_act_eq_zero _ (hK₁ k (by omega)) (hK₁ k (by omega)) (id_map_eq_zero (by omega))]
  simp only [Prod.fst_sum, apply_ite Prod.fst, Prod.fst_zero, Homotopy.toConeHom_map_apply]

omit [CharP R 2] in
/-- The box tensor product of {lean}`P` with the mapping cone of $`f + g` is block triangular, with
off-diagonal components those of $`f \boxtimes P` plus those of $`g \boxtimes P`. -/
private theorem typeABoxAct_cone_add_eq (hM : ∃ K, ∀ k, K ≤ k → Mm.act k = 0)
    (hM' : ∃ K, ∀ k, K ≤ k → Mm'.act k = 0) (hf : ∃ K, ∀ k, K ≤ k → f.map k = 0)
    (hg : ∃ K, ∀ k, K ≤ k → g.map k = 0) (n : ℕ) (a : Fin n → A) (ψ : Y → M × M') :
    P.typeABoxAct (f + g).cone n a ψ = fun y =>
      (P.typeABoxAct Mm n a (fun y => (ψ y).1) y,
        P.typeABoxAct Mm' n a (fun y => (ψ y).2) y +
          (P.typeABoxMapOfHom f n a + P.typeABoxMapOfHom g n a) (fun y => (ψ y).1) y) := by
  rw [P.typeABoxAct_cone_eq (f + g) hM hM' (exists_forall_ge_add_map_eq_zero hf hg),
    P.typeABoxMapOfHom_add f g hM hM' hf hg n, _root_.add_apply]

/-- *Homotopies induce homotopies.* Over a ring of characteristic two, a homotopy {lean}`H` between
morphisms {lean}`f` and {lean}`g` of $`A_\infty` modules from {lean}`M` to {lean}`M'`, all of whose
components vanish from some arity on, between modules whose operations do, induces a homotopy
$`H \boxtimes P` between $`f \boxtimes P` and $`g \boxtimes P`. Its components are the second
components of the map induced by the morphism $`(\operatorname{id}, H)` from {lean}`M` into the
mapping cone of $`f + g` ({forward}`TauCeti.TypeDAStructure.typeABoxHomotopy_map_apply`), and so the
sums, over the cuts of the inputs, of the components of {lean}`H` on the coefficient matrices of the
blocks ({forward}`TauCeti.TypeDAStructure.typeABoxHomotopy_map_apply_eq_sum`). -/
noncomputable def typeABoxHomotopy (H : Homotopy f g) (hM : ∃ K, ∀ k, K ≤ k → Mm.act k = 0)
    (hM' : ∃ K, ∀ k, K ≤ k → Mm'.act k = 0) (hf : ∃ K, ∀ k, K ≤ k → f.map k = 0)
    (hg : ∃ K, ∀ k, K ≤ k → g.map k = 0) (hH : ∃ K, ∀ k, K ≤ k → H.map k = 0) :
    Homotopy (P.typeABoxHom f hM hM' hf) (P.typeABoxHom g hM hM' hg) :=
  have hfg := exists_forall_ge_add_map_eq_zero hf hg
  have hΦ := H.exists_forall_ge_toConeHom_map_eq_zero hH
  UngradedAInfinityRightModuleHom.Homotopy.ofConeHom
    (P.typeABoxModule (f + g).cone (exists_forall_ge_cone_act_eq_zero hM hM' hfg))
    (LinearEquiv.arrowProdEquivProdArrow R (fun _ : Y => M) (fun _ : Y => M')) (fun n a ψ => by
      simp only [typeABoxModule_act, typeABoxHom_map, LinearEquiv.arrowProdEquivProdArrow_apply,
        P.typeABoxAct_cone_add_eq hM hM' hf hg]
      -- The two sides are the same pair of row vectors, up to eta.
      rfl)
    (P.typeABoxHom H.toConeHom hM _ hΦ) fun n a ψ => by
      rw [typeABoxHom_map, ← typeABoxMapOfHom_id P hM, LinearEquiv.arrowProdEquivProdArrow_apply]
      exact funext (P.fst_typeABoxMapOfHom_toConeHom H hM hM' hf hg hH n a ψ)

/-- The components of $`H \boxtimes P` are the second components of the map induced by the morphism
$`(\operatorname{id}, H)` into the mapping cone of $`f + g`. -/
theorem typeABoxHomotopy_map_apply (H : Homotopy f g) (hM : ∃ K, ∀ k, K ≤ k → Mm.act k = 0)
    (hM' : ∃ K, ∀ k, K ≤ k → Mm'.act k = 0) (hf : ∃ K, ∀ k, K ≤ k → f.map k = 0)
    (hg : ∃ K, ∀ k, K ≤ k → g.map k = 0) (hH : ∃ K, ∀ k, K ≤ k → H.map k = 0) (n : ℕ)
    (a : Fin n → A) (ψ : Y → M) (y : Y) :
    (P.typeABoxHomotopy H hM hM' hf hg hH).map n a ψ y =
      (P.typeABoxMapOfHom H.toConeHom n a ψ y).2 := by
  rw [typeABoxHomotopy, UngradedAInfinityRightModuleHom.Homotopy.ofConeHom_map_apply,
    typeABoxHom_map, LinearEquiv.arrowProdEquivProdArrow_apply]

/-- *The components of $`H \boxtimes P` as sums over cuts and paths.* If the operations of {lean}`M`
and {lean}`M'` and the components of {lean}`f`, {lean}`g` and {lean}`H` vanish from arity {lean}`K`
on, $`(H \boxtimes P)_{n+1}(\psi, a_1, \ldots, a_n)` has {lean}`y`-component the sum, over the
lengths $`k \le K`, the paths $`0 = x_0 \to \cdots \to x_k = n` cutting $`a_1, \ldots, a_n` into
blocks and the paths $`w_0 \to \cdots \to w_k = y` of generators of {lean}`P`, of
$`H_{k+1}(\psi w_0, \delta x_0 x_1 w_0 w_1, \ldots)`. -/
theorem typeABoxHomotopy_map_apply_eq_sum (H : Homotopy f g) {K : ℕ}
    (hM : ∀ k, K ≤ k → Mm.act k = 0) (hM' : ∀ k, K ≤ k → Mm'.act k = 0)
    (hf : ∀ k, K ≤ k → f.map k = 0) (hg : ∀ k, K ≤ k → g.map k = 0)
    (hH : ∀ k, K ≤ k → H.map k = 0) (n : ℕ) (a : Fin n → A) (ψ : Y → M) (y : Y) :
    (P.typeABoxHomotopy H ⟨K, hM⟩ ⟨K, hM'⟩ ⟨K, hf⟩ ⟨K, hg⟩ ⟨K, hH⟩).map n a ψ y =
      ∑ k ∈ range (K + 1), ∑ x : Fin (k + 1) → Fin (n + 1),
        if x 0 = 0 ∧ x (Fin.last k) = Fin.last n then ∑ w : Fin (k + 1) → Y,
          if w (Fin.last k) = y then
            H.map k (fun t => P.blockMatrix a (x t.castSucc) (x t.succ) (w t.castSucc) (w t.succ))
              (ψ (w 0))
          else 0
        else 0 := by
  rw [typeABoxHomotopy_map_apply,
    P.typeABoxMapOfHom_apply_eq_sum _ (toConeHom_cone_act_eq_zero H hM hM' hf hg hH)]
  simp only [Prod.snd_sum, apply_ite Prod.snd, Prod.snd_zero, Homotopy.toConeHom_map_apply]

end Homotopy

/-- *Homotopy invariance of $`M \boxtimes P` in the type {lean}`A` module.* Over a ring of
characteristic two, let {lean}`f` from {lean}`M` to {lean}`M'` and {lean}`g` from {lean}`M'` to
{lean}`M` be morphisms of $`A_\infty` modules and {lean}`H` a homotopy between $`g \circ f` and the
identity of {lean}`M`, with components vanishing from some arity on, between modules whose
operations do. Then $`(g \boxtimes P) \circ (f \boxtimes P)` is homotopic to the identity of
$`M \boxtimes P`, through $`H \boxtimes P`. With the same statement for $`f \circ g`, a homotopy
equivalence of bounded type {lean}`A` modules, given by bounded morphisms and homotopies, induces a
homotopy equivalence $`M \boxtimes P \simeq M' \boxtimes P` of type {lean}`A` modules over
{lean}`A`. -/
noncomputable def typeABoxHomotopyId [CharP R 2] (f : UngradedAInfinityRightModuleHom Mm Mm')
    (g : UngradedAInfinityRightModuleHom Mm' Mm)
    (H : Homotopy (g.comp f) (UngradedAInfinityRightModuleHom.id Mm))
    (hM : ∃ K, ∀ k, K ≤ k → Mm.act k = 0) (hM' : ∃ K, ∀ k, K ≤ k → Mm'.act k = 0)
    (hf : ∃ K, ∀ k, K ≤ k → f.map k = 0) (hg : ∃ K, ∀ k, K ≤ k → g.map k = 0)
    (hH : ∃ K, ∀ k, K ≤ k → H.map k = 0) :
    Homotopy ((P.typeABoxHom g hM' hM hg).comp (P.typeABoxHom f hM hM' hf))
      (UngradedAInfinityRightModuleHom.id (P.typeABoxModule Mm hM)) :=
  have hgf := exists_forall_ge_comp_map_eq_zero hf hg
  have hid := exists_forall_ge_id_map_eq_zero (Mm := Mm)
  (UngradedAInfinityRightModuleHom.Homotopy.ofEq
      (P.typeABoxHom_comp g f hM hM' hM hf hg hgf).symm).trans
    ((P.typeABoxHomotopy H hM hM hgf hid hH).trans
      (UngradedAInfinityRightModuleHom.Homotopy.ofEq (P.typeABoxHom_id hM hid)))

/-- The components of the homotopy between $`(g \boxtimes P) \circ (f \boxtimes P)` and the identity
are those of $`H \boxtimes P`. -/
@[simp]
theorem typeABoxHomotopyId_map [CharP R 2] (f : UngradedAInfinityRightModuleHom Mm Mm')
    (g : UngradedAInfinityRightModuleHom Mm' Mm)
    (H : Homotopy (g.comp f) (UngradedAInfinityRightModuleHom.id Mm))
    (hM : ∃ K, ∀ k, K ≤ k → Mm.act k = 0) (hM' : ∃ K, ∀ k, K ≤ k → Mm'.act k = 0)
    (hf : ∃ K, ∀ k, K ≤ k → f.map k = 0) (hg : ∃ K, ∀ k, K ≤ k → g.map k = 0)
    (hH : ∃ K, ∀ k, K ≤ k → H.map k = 0) (n : ℕ) :
    (P.typeABoxHomotopyId f g H hM hM' hf hg hH).map n =
      (P.typeABoxHomotopy H hM hM (exists_forall_ge_comp_map_eq_zero hf hg)
        exists_forall_ge_id_map_eq_zero hH).map n := by
  simp [typeABoxHomotopyId]

end TypeDAStructure

end TauCeti
