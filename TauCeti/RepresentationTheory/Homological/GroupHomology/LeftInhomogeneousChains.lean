/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.RepresentationTheory.Homological.GroupHomology.Functoriality
public import TauCeti.Data.Fin.Tuple.RevInv
import TauCeti.Data.Fin.Tuple.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Inhomogeneous chains with the left-action differential

Mathlib computes group homology $`H_n(G, A)` with the complex
{name}`groupHomology.inhomogeneousChains` of $`A`, whose $`n`-chains are finitely supported
functions $`G^n \to A` and whose differential lets the _first_ bar entry act on the coefficient
through its _inverse_:
$`d([g_1|\ldots|g_n] \otimes a) = [g_2|\ldots|g_n] \otimes g_1^{-1}a + \sum_j (-1)^j [g_1|\ldots|g_jg_{j+1}|\ldots|g_n] \otimes a + (-1)^n [g_1|\ldots|g_{n-1}] \otimes a`.

Many sources, notably Feng–Galatius–Venkatesh in their description of relative group homology, use
instead the left-action convention, in which the _last_ bar entry acts on the coefficient:
$`d([g_1|\ldots|g_n] \otimes a) = [g_1|\ldots|g_{n-1}] \otimes g_na + \sum_j (-1)^{n-j} [g_1|\ldots|g_jg_{j+1}|\ldots|g_n] \otimes a + (-1)^n [g_2|\ldots|g_n] \otimes a`.
In degree one this is $`d([g] \otimes a) = ga - a`, and the vanishing of a functional $`\alpha` on
the boundaries of $`2`-chains is the cocycle relation
$`\alpha(gg', a) = \alpha(g, g'a) + \alpha(g', a)`
({forward}`TauCeti.groupHomology.leftInhomogeneousChains.lsum_comp_d₂₁_eq_zero_iff`). This is the
relation satisfied by the cocycle $`g \cdot s(a) - s(g \cdot a)` of an extension by a module with
trivial $`G`-action, with a chosen section
({name (scope := "TauCeti.RepresentationTheory.TrivialKernelExtension")}`TauCeti.SectionedExtension.cocycle_mul`).

This file defines the left-action complex {forward}`TauCeti.groupHomology.leftInhomogeneousChains`
of $`A` and compares it with Mathlib's: reversing a bar and inverting its entries,
$`[g_1|\ldots|g_n] \otimes a \mapsto [g_n^{-1}|\ldots|g_1^{-1}] \otimes a`, is an involutive
isomorphism of chain complexes ({forward}`TauCeti.groupHomology.leftInhomogeneousChainsIso`, built
from the tuple involution {name}`Fin.revInv`). It is natural in the group and the coefficients, and
identifies the homology of the left-action complex with Mathlib's
$`\operatorname{groupHomology}(A, n)`.

The chain complex of the category {name}`CategoryTheory.SingleObj` of $`G` with coefficients in
$`A`, compared with Mathlib's inhomogeneous chains in
{module -checked}`TauCeti.AlgebraicTopology.SimplicialSet.Nerve.Homology.GroupHomology`, also lets
group elements act on the left, but indexes a bar by its composable string of arrows, which lists
the entries in the opposite order. This file instead keeps Mathlib's chain modules finitely
supported functions $`G^n \to A` and their indexing, and changes only the differential, so that both
conventions are available on the same chains.

## Main definitions

* {forward}`TauCeti.groupHomology.leftInhomogeneousChains` of $`A`: the inhomogeneous chains of $`A`
  with the left-action differential.
* {forward}`TauCeti.groupHomology.leftInhomogeneousChainsIso` of $`A`: its isomorphism with
  {name}`groupHomology.inhomogeneousChains` of $`A`, sending $`[g_1|\ldots|g_n] \otimes a` to
  $`[g_n^{-1}|\ldots|g_1^{-1}] \otimes a`.
* {forward}`TauCeti.groupHomology.leftChainsMap` applied to f and φ: the chain map
  $`[g_1|\ldots|g_n] \otimes a \mapsto [f g_1|\ldots|f g_n] \otimes \varphi a` induced by a group
  homomorphism $`f` and a compatible coefficient map $`\varphi`.
* {forward}`TauCeti.groupHomology.homologyLeftInhomogeneousChainsIso` of $`A` and $`n`: the induced
  isomorphism of the $`n`-th homology with $`\operatorname{groupHomology}(A, n)`.

## Main results

* {forward}`TauCeti.groupHomology.leftInhomogeneousChains.d_single`: the left-action differential on
  a single bar, with its low-degree cases
  {forward (full := TauCeti.groupHomology.leftInhomogeneousChains.d₁₀_single)}`d₁₀_single` and
  {forward (full := TauCeti.groupHomology.leftInhomogeneousChains.d₂₁_single)}`d₂₁_single`.
* {forward}`TauCeti.groupHomology.leftChainsMap_comp_leftInhomogeneousChainsIso_hom`: the comparison
  isomorphism commutes with Mathlib's {name}`groupHomology.chainsMap`.
* {forward}`TauCeti.groupHomology.homologyπ_comp_homologyLeftInhomogeneousChainsIso_hom`: the
  homology isomorphism sends the class of a left-action cycle to the class of its image under
  {forward (full := TauCeti.groupHomology.leftInhomogeneousChainsIso)}`leftInhomogeneousChainsIso`.

## References

* T. Feng, S. Galatius, A. Venkatesh, _The Galois action on symplectic K-theory_, Invent. Math.
  (2023), §7.1, equations (7.5)–(7.8).
* K. S. Brown, _Cohomology of Groups_, GTM 87, Springer, 1982, Chapter II.3.
-/

public section

noncomputable section

open CategoryTheory Finsupp

universe u

namespace TauCeti.groupHomology

variable {k G : Type u} [CommRing k] [Group G]

variable (A : Rep.{u} k G)

namespace leftInhomogeneousChains

/-- The differential of the inhomogeneous chains with the left-action convention,
$`d([g_1|\ldots|g_{n+1}] \otimes a) = [g_1|\ldots|g_n] \otimes g_{n+1}a + \sum_j (-1)^{n+1-j} [g_1|\ldots|g_jg_{j+1}|\ldots|g_{n+1}] \otimes a + (-1)^{n+1} [g_2|\ldots|g_{n+1}] \otimes a`.
-/
def d (n : ℕ) : ModuleCat.of k ((Fin (n + 1) → G) →₀ A) ⟶ ModuleCat.of k ((Fin n → G) →₀ A) :=
  ModuleCat.ofHom <| lsum k fun g => lsingle (Fin.init g) ∘ₗ A.ρ (g (Fin.last n)) +
    (Finset.univ.sum fun j : Fin n =>
      (-1 : k) ^ (n - j : ℕ) • lsingle (Fin.contractNth j.castSucc (· * ·) g)) +
    (-1 : k) ^ (n + 1) • lsingle (Fin.tail g)

variable {A} in
@[simp]
lemma d_single (n : ℕ) (g : Fin (n + 1) → G) (a : A) :
    (d A n).hom (single g a) = single (Fin.init g) (A.ρ (g (Fin.last n)) a) +
      (Finset.univ.sum fun j : Fin n =>
        (-1 : k) ^ (n - j : ℕ) • single (Fin.contractNth j.castSucc (· * ·) g) a) +
      (-1 : k) ^ (n + 1) • single (Fin.tail g) a := by
  simp [d]

/-- The isomorphism $`[g_1|\ldots|g_n] \otimes a \mapsto [g_n^{-1}|\ldots|g_1^{-1}] \otimes a` of
the {lean}`n`-chains, which is its own inverse. -/
def revInvLEquiv (n : ℕ) : ((Fin n → G) →₀ A) ≃ₗ[k] ((Fin n → G) →₀ A) :=
  Finsupp.domLCongr (Fin.revInv G n)

variable {A} in
@[simp]
lemma revInvLEquiv_single {n : ℕ} (g : Fin n → G) (a : A) :
    revInvLEquiv A n (single g a) = single (Fin.revInv G n g) a := by
  simp [revInvLEquiv]

@[simp]
lemma revInvLEquiv_symm (n : ℕ) : (revInvLEquiv A n).symm = revInvLEquiv A n := by
  ext g a : 2
  simp [revInvLEquiv, Finsupp.domLCongr_symm]

/-- Reversing and inverting bars carries the left-action differential to Mathlib's
inverse-action differential. -/
lemma d_comp_revInvLEquiv (n : ℕ) :
    d A n ≫ (revInvLEquiv A n).toModuleIso.hom =
      (revInvLEquiv A (n + 1)).toModuleIso.hom ≫ groupHomology.inhomogeneousChains.d A n := by
  ext g a : 3
  simp only [ModuleCat.hom_comp, LinearEquiv.toModuleIso_hom, LinearMap.coe_comp,
    Function.comp_apply, ModuleCat.hom_ofHom, LinearEquiv.coe_toLinearMap, lsingle_apply,
    revInvLEquiv_single]
  rw [d_single, groupHomology.inhomogeneousChains.d_single]
  -- Mathlib's first face is written as a `fun`, which is `Fin.tail` of the reversed tuple.
  have h_tail : (fun i => Fin.revInv G (n + 1) g i.succ) = Fin.revInv G n (Fin.init g) :=
    Fin.tail_revInv g
  simp only [map_add, map_sum, map_smul, revInvLEquiv_single, Fin.revInv_zero, inv_inv, h_tail,
    Fin.sum_univ_castSucc, Fin.contractNth_last, Fin.init_revInv,
    Fin.contractNth_castSucc_revInv, Fin.val_last, Fin.val_castSucc, add_assoc]
  congr 2
  rw [← Equiv.sum_comp Fin.revPerm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fin.revPerm_apply, Fin.val_rev]
  congr 2
  omega

/-- The left-action differential is Mathlib's inverse-action differential conjugated by the
involution $`[g_1|\ldots|g_n] \otimes a \mapsto [g_n^{-1}|\ldots|g_1^{-1}] \otimes a`. -/
lemma d_eq (n : ℕ) :
    d A n = (revInvLEquiv A (n + 1)).toModuleIso.hom ≫
      groupHomology.inhomogeneousChains.d A n ≫ (revInvLEquiv A n).toModuleIso.inv := by
  rw [← Category.assoc, ← d_comp_revInvLEquiv, Category.assoc, Iso.hom_inv_id, Category.comp_id]

lemma d_comp_d (n : ℕ) : d A (n + 1) ≫ d A n = 0 := by
  rw [d_eq, d_eq]
  simp only [Category.assoc, Iso.inv_hom_id_assoc,
    reassoc_of% (groupHomology.inhomogeneousChains.d_comp_d A n)]
  simp

end leftInhomogeneousChains

open leftInhomogeneousChains

/-- The inhomogeneous chains of {lean}`A` with the left-action differential,
$`d([g_1|\ldots|g_n] \otimes a) = [g_1|\ldots|g_{n-1}] \otimes g_na + \sum_j (-1)^{n-j} [g_1|\ldots|g_jg_{j+1}|\ldots|g_n] \otimes a + (-1)^n [g_2|\ldots|g_n] \otimes a`.
Its $`n`-chains are finitely supported functions $`G^n \to A`, as for
{lean}`groupHomology.inhomogeneousChains A`. -/
abbrev leftInhomogeneousChains : ChainComplex (ModuleCat k) ℕ :=
  ChainComplex.of (fun n => ModuleCat.of k ((Fin n → G) →₀ A)) (fun n => d A n) (d_comp_d A)

lemma leftInhomogeneousChains.d_def (n : ℕ) :
    (leftInhomogeneousChains A).d (n + 1) n = d A n := by
  simp [leftInhomogeneousChains]

variable {A} in
/-- Two maps out of the left-action {lean}`n`-chains agree once they agree on every bar
$`[g_1|\ldots|g_n]`. -/
@[ext]
lemma leftInhomogeneousChains.ext {n : ℕ} {M : ModuleCat k}
    {x y : (leftInhomogeneousChains A).X n ⟶ M}
    (h : ∀ g : Fin n → G, ModuleCat.ofHom (lsingle g) ≫ x = ModuleCat.ofHom (lsingle g) ≫ y) :
    x = y :=
  ModuleCat.hom_ext <| lhom_ext' fun g => ModuleCat.hom_ext_iff.1 (h g)

/-- The left-action inhomogeneous chains are isomorphic to Mathlib's inhomogeneous chains, by
$`[g_1|\ldots|g_n] \otimes a \mapsto [g_n^{-1}|\ldots|g_1^{-1}] \otimes a` in every degree. -/
def leftInhomogeneousChainsIso :
    leftInhomogeneousChains A ≅ groupHomology.inhomogeneousChains A :=
  HomologicalComplex.Hom.isoOfComponents (fun n => (revInvLEquiv A n).toModuleIso) <| by
    rintro i j rfl
    simpa [leftInhomogeneousChains.d_def, groupHomology.inhomogeneousChains.d_def] using
      (d_comp_revInvLEquiv A j).symm

variable {A}

@[simp]
lemma leftInhomogeneousChainsIso_hom_f_single {n : ℕ} (g : Fin n → G) (a : A) :
    ((leftInhomogeneousChainsIso A).hom.f n).hom (single g a) =
      single (Fin.revInv G n g) a := by
  simp [leftInhomogeneousChainsIso]

@[simp]
lemma leftInhomogeneousChainsIso_inv_f_single {n : ℕ} (g : Fin n → G) (a : A) :
    ((leftInhomogeneousChainsIso A).inv.f n).hom (single g a) =
      single (Fin.revInv G n g) a := by
  simp [leftInhomogeneousChainsIso, LinearEquiv.toModuleIso_inv]

namespace leftInhomogeneousChains

/-- In degree one the left-action differential is $`d([g] \otimes a) = g a - a`. -/
lemma d₁₀_single (g : G) (a : A) :
    (d A 0).hom (single ![g] a) = single ![] (A.ρ g a - a) := by
  rw [d_single, single_sub]
  simp only [Fin.last_zero, Matrix.cons_val_zero, Finset.univ_eq_empty, Finset.sum_empty,
    add_zero, zero_add, pow_one, neg_one_smul, sub_eq_add_neg]
  congr 2
  exact Subsingleton.elim _ _

/-- In degree two the left-action differential is
$`d([g|g'] \otimes a) = [g] \otimes g'a - [gg'] \otimes a + [g'] \otimes a`. -/
lemma d₂₁_single (g g' : G) (a : A) :
    (d A 1).hom (single ![g, g'] a) =
      single ![g] (A.ρ g' a) - single ![g * g'] a + single ![g'] a := by
  rw [d_single]
  simp only [Fin.sum_univ_one, Fin.val_zero, Nat.sub_zero, pow_one, neg_one_smul, Nat.reduceAdd,
    even_two, Even.neg_one_pow, one_smul, ← sub_eq_add_neg]
  have h_init : Fin.init ![g, g'] = ![g] := by
    ext i
    fin_cases i
    rfl
  have h_contract : Fin.contractNth (Fin.castSucc 0) (· * ·) ![g, g'] = ![g * g'] := by
    ext i
    fin_cases i
    rfl
  have h_tail : Fin.tail ![g, g'] = ![g'] := by
    ext i
    fin_cases i
    rfl
  rw [h_init, h_contract, h_tail]
  simp

/-- A {lean}`k`-linear functional on $`1`-chains, given by $`[g] \otimes a \mapsto \alpha(g, a)`,
vanishes on the boundaries of $`2`-chains exactly when {lean}`α` satisfies the cocycle relation
$`\alpha(gg', a) = \alpha(g, g'a) + \alpha(g', a)`. -/
lemma lsum_comp_d₂₁_eq_zero_iff {T : Type*} [AddCommMonoid T] [Module k T]
    (α : G → A →ₗ[k] T) :
    (lsum k fun g : Fin 1 → G => α (g 0)) ∘ₗ (d A 1).hom = 0 ↔
      ∀ (g g' : G) (a : A), α (g * g') a = α g (A.ρ g' a) + α g' a := by
  -- A module over a ring is an additive group.
  let := Module.addCommMonoidToAddCommGroup k (M := T)
  constructor
  · intro h g g' a
    have := LinearMap.congr_fun h (single ![g, g'] a)
    rw [LinearMap.comp_apply, LinearMap.zero_apply] at this
    rw [d₂₁_single] at this
    simp only [map_add, map_sub, lsum_single, Matrix.cons_val_zero] at this
    rw [eq_comm, ← sub_eq_zero, ← this]
    abel
  · intro h
    refine lhom_ext fun g a => ?_
    have hg : g = ![g 0, g 1] := by
      ext i
      fin_cases i <;> rfl
    rw [LinearMap.comp_apply, LinearMap.zero_apply, hg, d₂₁_single]
    simp only [map_add, map_sub, lsum_single, Matrix.cons_val_zero, h]
    abel

end leftInhomogeneousChains

variable (A) in
/-- The {lean}`n`-th homology of the left-action inhomogeneous chains is the group homology
$`H_n(G, A)`, through {name}`leftInhomogeneousChainsIso`. -/
def homologyLeftInhomogeneousChainsIso (n : ℕ) :
    (leftInhomogeneousChains A).homology n ≅ groupHomology A n :=
  HomologicalComplex.homologyMapIso (leftInhomogeneousChainsIso A) n

@[simp]
lemma homologyLeftInhomogeneousChainsIso_hom (n : ℕ) :
    (homologyLeftInhomogeneousChainsIso A n).hom =
      HomologicalComplex.homologyMap (leftInhomogeneousChainsIso A).hom n :=
  (rfl)

@[simp]
lemma homologyLeftInhomogeneousChainsIso_inv (n : ℕ) :
    (homologyLeftInhomogeneousChainsIso A n).inv =
      HomologicalComplex.homologyMap (leftInhomogeneousChainsIso A).inv n :=
  (rfl)

/-- The comparison of homology sends the class of a left-action cycle $`z` to the class of the
Mathlib cycle obtained from $`z` by reversing and inverting its bars. -/
@[reassoc]
lemma homologyπ_comp_homologyLeftInhomogeneousChainsIso_hom (n : ℕ) :
    (leftInhomogeneousChains A).homologyπ n ≫ (homologyLeftInhomogeneousChainsIso A n).hom =
      HomologicalComplex.cyclesMap (leftInhomogeneousChainsIso A).hom n ≫
        groupHomology.π A n := by
  rw [homologyLeftInhomogeneousChainsIso_hom, HomologicalComplex.homologyπ_naturality]

section Functoriality

variable {H : Type u} [Group H] (f : G →* H) {B : Rep.{u} k H} (φ : A ⟶ Rep.res f B)

/-- The chain map $`[g_1|\ldots|g_n] \otimes a \mapsto [f g_1|\ldots|f g_n] \otimes \varphi a` of
left-action inhomogeneous chains induced by a group homomorphism {lean}`f : G →* H` and a
coefficient map $`\varphi : A \longrightarrow \operatorname{Res}_f B`. It is Mathlib's
{lean}`groupHomology.chainsMap f φ` transported along the comparison isomorphisms. -/
def leftChainsMap : leftInhomogeneousChains A ⟶ leftInhomogeneousChains B :=
  (leftInhomogeneousChainsIso A).hom ≫ groupHomology.chainsMap f φ ≫
    (leftInhomogeneousChainsIso B).inv

@[simp]
lemma leftChainsMap_f_single {n : ℕ} (g : Fin n → G) (a : A) :
    ((leftChainsMap f φ).f n).hom (single g a) = single (f ∘ g) (φ.hom a) := by
  simp only [leftChainsMap, HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.coe_comp,
    Function.comp_apply]
  rw [leftInhomogeneousChainsIso_hom_f_single, groupHomology.chainsMap_f_single,
    leftInhomogeneousChainsIso_inv_f_single, Fin.comp_revInv, Fin.revInv_revInv]

@[reassoc (attr := simp)]
lemma leftChainsMap_comp_leftInhomogeneousChainsIso_hom :
    leftChainsMap f φ ≫ (leftInhomogeneousChainsIso B).hom =
      (leftInhomogeneousChainsIso A).hom ≫ groupHomology.chainsMap f φ := by
  simp [leftChainsMap]

@[simp]
lemma leftChainsMap_id : leftChainsMap (MonoidHom.id G) (𝟙 A) = 𝟙 _ := by
  simp [leftChainsMap]

lemma leftChainsMap_comp {K : Type u} [Group K] (g : H →* K) {C : Rep.{u} k K}
    (ψ : B ⟶ Rep.res g C) :
    leftChainsMap (g.comp f) (φ ≫ (Rep.resFunctor f).map ψ) =
      leftChainsMap f φ ≫ leftChainsMap g ψ := by
  simp only [leftChainsMap]
  rw [groupHomology.chainsMap_comp]
  simp

/-- The comparison of homology commutes with the maps induced by {lean}`f` and {lean}`φ`: on
left-action chains by {lean}`leftChainsMap f φ`, and on group homology by
{lean}`groupHomology.map f φ`. -/
@[reassoc]
lemma homologyMap_leftChainsMap_comp_homologyLeftInhomogeneousChainsIso_hom (n : ℕ) :
    HomologicalComplex.homologyMap (leftChainsMap f φ) n ≫
        (homologyLeftInhomogeneousChainsIso B n).hom =
      (homologyLeftInhomogeneousChainsIso A n).hom ≫ groupHomology.map f φ n := by
  simp only [homologyLeftInhomogeneousChainsIso_hom, groupHomology.map,
    ← HomologicalComplex.homologyMap_comp,
    leftChainsMap_comp_leftInhomogeneousChainsIso_hom]

end Functoriality

end TauCeti.groupHomology
