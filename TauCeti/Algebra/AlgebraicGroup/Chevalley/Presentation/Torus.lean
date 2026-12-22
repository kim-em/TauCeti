/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Chevalley.Presentation.SimpleWeyl
import Mathlib.GroupTheory.NoncommPiCoprod
import scripts.DocRoles

set_option doc.verso true

/-!
# The torus of Steinberg's presented group

For a valid Dynkin type $`t` and a commutative ring $`A`, let $`\mathrm{St}` be the group presented
by Steinberg's relations, {name}`TauCeti.DynkinType.steinbergRelators`. Its *coroot words*
$`H_{\gamma}(s) = W_{\gamma}(s) W_{\gamma}(1)^{-1}` form a homomorphism from $`A^\times` to
$`\mathrm{St}` for every root $`\gamma`, by the multiplicativity relators. This file shows that the
coroot words at the simple roots behave in $`\mathrm{St}` exactly as the simple coroots of the
simply connected Chevalley group $`G_{\mathrm{sc}}(t)`:

* $`H_{\alpha_i}(s)` acts on every root generator through the Cartan integer,
  $`H_{\alpha_i}(s) X_{\gamma}(u) H_{\alpha_i}(s)^{-1} = X_{\gamma}(s^{\langle \gamma, \alpha_i^\vee \rangle} u)`;
* consequently $`H_{\alpha_i}(s)` commutes with every coroot word $`H_{\gamma}(s')`;
* so the coroot words at the simple roots assemble into a homomorphism $`T` from
  $`\operatorname{Fin}(\operatorname{rank}(t)) \to A^\times` to $`\mathrm{St}`,
  $`s \mapsto \prod_i H_{\alpha_i}(s_i)`, the torus of $`\mathrm{St}`, which acts on each root
  generator through its root, $`T(s) X_{\gamma}(u) T(s)^{-1} = X_{\gamma}(\gamma(s) u)`;
* Steinberg's homomorphism $`X_{\gamma}(u) \mapsto x_{\gamma}(u)` carries $`T` to the torus of
  $`G_{\mathrm{sc}}(t)` in fundamental-weight coordinates, so $`T` is injective and Steinberg's
  homomorphism is injective on its range.

The conjugation formula at a root $`\gamma \ne \pm\alpha_i` is transported from
$`G_{\mathrm{sc}}(t)` through the injectivity of Steinberg's homomorphism on the positive and
negative subgroups, using that $`W_{\alpha_i}(s)` normalizes the punctured positive and negative
subgroups; at $`\gamma = \pm\alpha_i` it follows from the rank-one relations alone. Everything holds
over every commutative ring.

In Steinberg's proof that his relations present $`G_{\mathrm{sc}}(t)` over a field, the isomorphism
of the torus of $`\mathrm{St}` with that of $`G_{\mathrm{sc}}(t)`, together with the isomorphisms
$`\hat{U} \cong U` and $`\hat{U}^- \cong U^-` of the positive and negative subgroups, makes his
homomorphism injective on the Borel subgroup of $`\mathrm{St}`.

## Main definitions

All declarations are in the namespace {name}`TauCeti.DynkinType`.

* {forward (full := TauCeti.DynkinType.steinbergCoroot)}`steinbergCoroot`: the coroot words
  $`H_{\gamma}`, a homomorphism from $`A^\times` to $`\mathrm{St}`.
* {forward (full := TauCeti.DynkinType.steinbergTorus)}`steinbergTorus`: the torus $`T` from
  $`\operatorname{Fin}(\operatorname{rank}(t)) \to A^\times` to $`\mathrm{St}`,
  $`s \mapsto \prod_i H_{\alpha_i}(s_i)`.

## Main results

* {forward (full := TauCeti.DynkinType.ChevalleyDatum.steinbergLift_steinbergCoroot)}`ChevalleyDatum.steinbergLift_steinbergCoroot`:
  Steinberg's homomorphism carries $`H_{\gamma}(s)` to the coroot value $`h_{\gamma}(s)` of every
  Chevalley datum.
* {forward (full := TauCeti.DynkinType.steinbergWeylElement_mul_self)}`steinbergWeylElement_mul_self`:
  $`W_{\gamma}(1)^2 = H_{\gamma}(-1)`.
* {forward (full := TauCeti.DynkinType.steinbergCoroot_conj_steinbergRootSubgroup_self)}`steinbergCoroot_conj_steinbergRootSubgroup_self`:
  the rank-one relation $`H_{\gamma}(s) X_{\gamma}(u) H_{\gamma}(s)^{-1} = X_{\gamma}(s^2 u)`, and
  its companion at $`-\gamma`.
* {forward (full := TauCeti.DynkinType.steinbergCoroot_simpleIndex_conj_steinbergRootSubgroup)}`steinbergCoroot_simpleIndex_conj_steinbergRootSubgroup`:
  the action of $`H_{\alpha_i}(s)` on the root generators at every root.
* {forward (full := TauCeti.DynkinType.commute_steinbergCoroot_simpleIndex)}`commute_steinbergCoroot_simpleIndex`:
  $`H_{\alpha_i}(s)` commutes with every coroot word.
* {forward (full := TauCeti.DynkinType.steinbergTorus_conj_steinbergRootSubgroup)}`steinbergTorus_conj_steinbergRootSubgroup`:
  the action of the torus on the root generators.
* {forward (full := TauCeti.DynkinType.range_steinbergTorus_le_normalizer_steinbergSubsystemSubgroup)}`range_steinbergTorus_le_normalizer_steinbergSubsystemSubgroup`:
  the torus normalizes every root-set subgroup.
* {forward (full := TauCeti.DynkinType.ChevalleyDatum.steinbergLift_steinbergTorus)}`ChevalleyDatum.steinbergLift_steinbergTorus`:
  Steinberg's homomorphism carries $`T` into the torus of every Chevalley datum, by restriction of
  characters to its weight lattice.
* {forward (full := TauCeti.DynkinType.steinbergTorus_injective)}`steinbergTorus_injective` and
  {forward (full := TauCeti.DynkinType.injOn_steinbergLift_range_steinbergTorus)}`injOn_steinbergLift_range_steinbergTorus`.

## References

* R. Steinberg, _Lectures on Chevalley Groups_, Chapter 3, Lemmas 19 and 20, and Chapter 6, proof
  of Theorem 8.
* R. W. Carter, _Simple Groups of Lie Type_, Chapter 12.
-/

public section

open Multiplicative

namespace TauCeti.DynkinType

universe u

/-! ## Coroot words -/

section Coroot

variable (t : DynkinType) (ht : t.Valid) (A : Type u) [CommRing A]

/-- *The coroot words of Steinberg's presented group*:
$`H_{\gamma}(s) = W_{\gamma}(s) W_{\gamma}(1)^{-1}`, a homomorphism from $`A^\times` to
$`\mathrm{St}` by the multiplicativity relators. -/
noncomputable def steinbergCoroot (γ : Fin t.numRoots) :
    Aˣ →* PresentedGroup (t.steinbergRelators ht A) where
  toFun s := t.steinbergWeylElement ht A γ s * (t.steinbergWeylElement ht A γ 1)⁻¹
  map_one' := mul_inv_cancel _
  map_mul' s s' := by
    have h := PresentedGroup.mk_eq_mk_of_mul_inv_mem
      ((t.mem_steinbergRelators ht A).mpr (IsSteinbergRelator.coroot_mul γ s s'))
    simp only [steinbergWeylWord_def, map_mul, map_inv, ← steinbergRootSubgroup_ofAdd] at h
    simp only [steinbergWeylElement_eq]
    exact h.symm

/-- The coroot word is $`H_{\gamma}(s) = W_{\gamma}(s) W_{\gamma}(1)^{-1}`. -/
theorem steinbergCoroot_apply (γ : Fin t.numRoots) (s : Aˣ) :
    t.steinbergCoroot ht A γ s =
      t.steinbergWeylElement ht A γ s * (t.steinbergWeylElement ht A γ 1)⁻¹ :=
  (rfl)

end Coroot

variable {t : DynkinType} {ht : t.Valid} {A : Type u} [CommRing A]

/-- Steinberg's homomorphism carries the coroot word $`H_{\gamma}(s)` to the coroot value
$`h_{\gamma}(s)` of every Chevalley datum. -/
@[simp]
theorem ChevalleyDatum.steinbergLift_steinbergCoroot (D : ChevalleyDatum t ht) (A : Type u)
    [CommRing A] (γ : Fin t.numRoots) (s : Aˣ) :
    D.steinbergLift A (t.steinbergCoroot ht A γ s) = D.corootPoints γ A s := by
  rw [steinbergCoroot_apply, map_mul, map_inv, steinbergLift_steinbergWeylElement,
    steinbergLift_steinbergWeylElement, weylElement_mul_inv_weylElement, inv_one, mul_one]

/-- The coroot word is $`H_{\gamma}(s) = W_{\gamma}(s) W_{\gamma}(-1)`. -/
theorem steinbergCoroot_eq_mul_steinbergWeylElement_neg_one (γ : Fin t.numRoots) (s : Aˣ) :
    t.steinbergCoroot ht A γ s =
      t.steinbergWeylElement ht A γ s * t.steinbergWeylElement ht A γ (-1) := by
  rw [steinbergCoroot_apply, steinbergWeylElement_inv]

/-- *The square of Steinberg's Weyl element* is a coroot word: $`W_{\gamma}(1)^2 = H_{\gamma}(-1)`.
-/
@[simp]
theorem steinbergWeylElement_mul_self (γ : Fin t.numRoots) :
    t.steinbergWeylElement ht A γ 1 * t.steinbergWeylElement ht A γ 1 =
      t.steinbergCoroot ht A γ (-1) := by
  have h : t.steinbergCoroot ht A γ (-1) = (t.steinbergCoroot ht A γ (-1))⁻¹ := by
    rw [← map_inv, inv_neg, inv_one]
  rw [h, steinbergCoroot_apply, ← steinbergWeylElement_inv, mul_inv_rev, inv_inv]

/-- Conjugation by a coroot word is conjugation by $`W_{\gamma}(-1)` followed by conjugation by
$`W_{\gamma}(s)`:
$`H_{\gamma}(s) x H_{\gamma}(s)^{-1} = W_{\gamma}(s) (W_{\gamma}(-1) x W_{\gamma}(-1)^{-1}) W_{\gamma}(s)^{-1}`.
-/
theorem steinbergCoroot_mul_mul_inv (γ : Fin t.numRoots) (s : Aˣ)
    (x : PresentedGroup (t.steinbergRelators ht A)) :
    t.steinbergCoroot ht A γ s * x * (t.steinbergCoroot ht A γ s)⁻¹ =
      t.steinbergWeylElement ht A γ s *
        (t.steinbergWeylElement ht A γ (-1) * x * (t.steinbergWeylElement ht A γ (-1))⁻¹) *
        (t.steinbergWeylElement ht A γ s)⁻¹ := by
  rw [steinbergCoroot_eq_mul_steinbergWeylElement_neg_one]
  group

/-- *The rank-one action of a coroot word on its own root*:
$`H_{\gamma}(s) X_{\gamma}(u) H_{\gamma}(s)^{-1} = X_{\gamma}(s^2 u)`, from the rank-one relations
alone. -/
theorem steinbergCoroot_conj_steinbergRootSubgroup_self (γ : Fin t.numRoots) (s : Aˣ) (u : A) :
    t.steinbergCoroot ht A γ s * t.steinbergRootSubgroup ht A γ (ofAdd u) *
        (t.steinbergCoroot ht A γ s)⁻¹ =
      t.steinbergRootSubgroup ht A γ (ofAdd ((s : A) ^ 2 * u)) := by
  rw [steinbergCoroot_mul_mul_inv, steinbergWeylElement_conj_steinbergRootSubgroup_self,
    steinbergWeylElement_conj_steinbergRootSubgroup_reflectionPerm_self]
  simp

/-- *The rank-one action of a coroot word on the opposite root*:
$`H_{\gamma}(s) X_{-\gamma}(u) H_{\gamma}(s)^{-1} = X_{-\gamma}(s^{-2} u)`, from the rank-one
relations alone. -/
theorem steinbergCoroot_conj_steinbergRootSubgroup_reflectionPerm_self (γ : Fin t.numRoots)
    (s : Aˣ) (u : A) :
    t.steinbergCoroot ht A γ s *
        t.steinbergRootSubgroup ht A ((t.simplyConnectedRootDatum ht).reflectionPerm γ γ)
          (ofAdd u) * (t.steinbergCoroot ht A γ s)⁻¹ =
      t.steinbergRootSubgroup ht A ((t.simplyConnectedRootDatum ht).reflectionPerm γ γ)
        (ofAdd (((s⁻¹ : Aˣ) : A) ^ 2 * u)) := by
  rw [steinbergCoroot_mul_mul_inv,
    steinbergWeylElement_conj_steinbergRootSubgroup_reflectionPerm_self,
    steinbergWeylElement_conj_steinbergRootSubgroup_self]
  simp

/-! ## The action of the simple coroot words on the root generators -/

/-- *The action of a simple coroot word on the root generators.* For a simple root $`\alpha_i`, a
unit {lean}`s`, every root {lean}`γ` and every {lean}`u`,
$`H_{\alpha_i}(s) X_{\gamma}(u) H_{\alpha_i}(s)^{-1} = X_{\gamma}(s^{\langle \gamma, \alpha_i^\vee \rangle} u)`,
over every commutative ring. -/
theorem steinbergCoroot_simpleIndex_conj_steinbergRootSubgroup (i : Fin t.rank)
    (γ : Fin t.numRoots) (s : Aˣ) (u : A) :
    t.steinbergCoroot ht A (t.simpleIndex ht i) s * t.steinbergRootSubgroup ht A γ (ofAdd u) *
        (t.steinbergCoroot ht A (t.simpleIndex ht i) s)⁻¹ =
      t.steinbergRootSubgroup ht A γ
        (ofAdd (((s ^ (t.simplyConnectedRootDatum ht).pairing γ (t.simpleIndex ht i) : Aˣ) : A) *
          u)) := by
  by_cases h₁ : γ = t.simpleIndex ht i
  · subst h₁
    rw [steinbergCoroot_conj_steinbergRootSubgroup_self, RootPairing.pairing_same]
    simp
  by_cases h₂ : γ = (t.simplyConnectedRootDatum ht).reflectionPerm (t.simpleIndex ht i)
    (t.simpleIndex ht i)
  · subst h₂
    rw [steinbergCoroot_conj_steinbergRootSubgroup_reflectionPerm_self,
      RootPairing.pairing_reflectionPerm_self_left, RootPairing.pairing_same]
    simp
  -- At the other roots, transport the formula from `G_sc(t)`.
  refine conj_steinbergRootSubgroup_of_mem_closure_steinbergWeylElement_simpleIndex ?_ h₁ h₂
    (Or.inl rfl) u _ ?_
  · rw [steinbergCoroot_apply]
    exact mul_mem (Subgroup.subset_closure ⟨s, rfl⟩) (inv_mem (Subgroup.subset_closure ⟨1, rfl⟩))
  · rw [ChevalleyDatum.steinbergLift_steinbergCoroot]
    exact (t.scChevalleyDatum ht).corootPoints_conj_rootSubgroupPoints (t.simpleIndex ht i) A γ s u

/-! ## Commutation of coroot words -/

/-- An element {lean}`g` rescaling the generators at {lean}`γ` by a unit {lean}`c` and those at
$`-\gamma` by $`c^{-1}` conjugates Steinberg's Weyl element $`W_{\gamma}(s)` to $`W_{\gamma}(c s)`.
-/
theorem mul_steinbergWeylElement_mul_inv_of_forall_conj
    {g : PresentedGroup (t.steinbergRelators ht A)} {γ : Fin t.numRoots} {c : Aˣ}
    (hpos : ∀ u : A, g * t.steinbergRootSubgroup ht A γ (ofAdd u) * g⁻¹ =
      t.steinbergRootSubgroup ht A γ (ofAdd ((c : A) * u)))
    (hneg : ∀ u : A,
      g * t.steinbergRootSubgroup ht A ((t.simplyConnectedRootDatum ht).reflectionPerm γ γ)
          (ofAdd u) * g⁻¹ =
        t.steinbergRootSubgroup ht A ((t.simplyConnectedRootDatum ht).reflectionPerm γ γ)
          (ofAdd (((c⁻¹ : Aˣ) : A) * u)))
    (s : Aˣ) :
    g * t.steinbergWeylElement ht A γ s * g⁻¹ = t.steinbergWeylElement ht A γ (c * s) := by
  rw [steinbergWeylElement_eq, steinbergWeylElement_eq]
  calc _ = g * t.steinbergRootSubgroup ht A γ (ofAdd (s : A)) * g⁻¹ *
        (g * t.steinbergRootSubgroup ht A ((t.simplyConnectedRootDatum ht).reflectionPerm γ γ)
          (ofAdd (-((s⁻¹ : Aˣ) : A))) * g⁻¹) *
        (g * t.steinbergRootSubgroup ht A γ (ofAdd (s : A)) * g⁻¹) := by group
    _ = _ := by
      rw [hpos, hneg, mul_inv, Units.val_mul, Units.val_mul, mul_neg]

/-- An element {lean}`g` rescaling the generators at {lean}`γ` by a unit {lean}`c` and those at
$`-\gamma` by $`c^{-1}` commutes with every coroot word $`H_{\gamma}(s)`. -/
theorem commute_steinbergCoroot_of_forall_conj
    {g : PresentedGroup (t.steinbergRelators ht A)} {γ : Fin t.numRoots} {c : Aˣ}
    (hpos : ∀ u : A, g * t.steinbergRootSubgroup ht A γ (ofAdd u) * g⁻¹ =
      t.steinbergRootSubgroup ht A γ (ofAdd ((c : A) * u)))
    (hneg : ∀ u : A,
      g * t.steinbergRootSubgroup ht A ((t.simplyConnectedRootDatum ht).reflectionPerm γ γ)
          (ofAdd u) * g⁻¹ =
        t.steinbergRootSubgroup ht A ((t.simplyConnectedRootDatum ht).reflectionPerm γ γ)
          (ofAdd (((c⁻¹ : Aˣ) : A) * u)))
    (s : Aˣ) :
    Commute g (t.steinbergCoroot ht A γ s) := by
  rw [Commute, SemiconjBy, ← mul_inv_eq_iff_eq_mul]
  calc
    _ = g * t.steinbergWeylElement ht A γ s * g⁻¹ *
        (g * t.steinbergWeylElement ht A γ 1 * g⁻¹)⁻¹ := by
      rw [steinbergCoroot_apply]
      group
    _ = t.steinbergCoroot ht A γ (c * s) * (t.steinbergCoroot ht A γ c)⁻¹ := by
      rw [mul_steinbergWeylElement_mul_inv_of_forall_conj hpos hneg,
        mul_steinbergWeylElement_mul_inv_of_forall_conj hpos hneg, steinbergCoroot_apply,
        steinbergCoroot_apply, mul_one]
      group
    _ = _ := by
      rw [← map_inv, ← map_mul, mul_comm c s, mul_inv_cancel_right]

/-- *The simple coroot words commute with every coroot word*: $`H_{\alpha_i}(s)` and
$`H_{\gamma}(s')` commute for every simple root $`\alpha_i`, root {lean}`γ` and units {lean}`s`,
{lean}`s'`. -/
theorem commute_steinbergCoroot_simpleIndex (i : Fin t.rank) (γ : Fin t.numRoots) (s s' : Aˣ) :
    Commute (t.steinbergCoroot ht A (t.simpleIndex ht i) s) (t.steinbergCoroot ht A γ s') :=
  commute_steinbergCoroot_of_forall_conj
    (c := s ^ (t.simplyConnectedRootDatum ht).pairing γ (t.simpleIndex ht i))
    (steinbergCoroot_simpleIndex_conj_steinbergRootSubgroup i γ s) (fun u => by
      rw [steinbergCoroot_simpleIndex_conj_steinbergRootSubgroup,
        RootPairing.pairing_reflectionPerm_self_left, zpow_neg]) s'

/-! ## The torus -/

variable (t ht A) in
/-- *The torus of Steinberg's presented group*: $`T(s) = \prod_i H_{\alpha_i}(s_i)`, a homomorphism
from {lean}`Fin t.rank → Aˣ` to $`\mathrm{St}` because the simple coroot words commute. Its
parameter is read in fundamental-weight coordinates, like that of the torus of
$`G_{\mathrm{sc}}(t)`. -/
noncomputable def steinbergTorus :
    (Fin t.rank → Aˣ) →* PresentedGroup (t.steinbergRelators ht A) :=
  MonoidHom.noncommPiCoprod (fun i => t.steinbergCoroot ht A (t.simpleIndex ht i))
    fun _ j _ s s' => commute_steinbergCoroot_simpleIndex _ (t.simpleIndex ht j) s s'

/-- The torus at the {lean}`i`-th coordinate is the simple coroot word:
$`T(\operatorname{Pi.mulSingle}(i, s)) = H_{\alpha_i}(s)`. -/
@[simp]
theorem steinbergTorus_mulSingle (i : Fin t.rank) (s : Aˣ) :
    t.steinbergTorus ht A (Pi.mulSingle i s) = t.steinbergCoroot ht A (t.simpleIndex ht i) s :=
  MonoidHom.noncommPiCoprod_mulSingle (fun i => t.steinbergCoroot ht A (t.simpleIndex ht i)) i s

/-- A simple Weyl element is a torus point times the simple Weyl element at $`1`:
$`W_{\alpha_i}(s) = T(\operatorname{Pi.mulSingle}(i, s))\, W_{\alpha_i}(1)`. -/
theorem steinbergWeylElement_simpleIndex_eq_steinbergTorus_mul (i : Fin t.rank) (s : Aˣ) :
    t.steinbergWeylElement ht A (t.simpleIndex ht i) s =
      t.steinbergTorus ht A (Pi.mulSingle i s) *
        t.steinbergWeylElement ht A (t.simpleIndex ht i) 1 := by
  rw [steinbergTorus_mulSingle, steinbergCoroot_apply, inv_mul_cancel_right]

/-- The range of the torus is generated by the simple coroot words. -/
theorem range_steinbergTorus :
    (t.steinbergTorus ht A).range =
      ⨆ i, (t.steinbergCoroot ht A (t.simpleIndex ht i)).range :=
  MonoidHom.noncommPiCoprod_range _

/-- *The action of the torus on the root generators*:
$`T(s) X_{\gamma}(u) T(s)^{-1} = X_{\gamma}(\gamma(s) u)`, where
$`\gamma(s) = \prod_i s_i^{\gamma_i}` is the root {lean}`γ` in fundamental-weight coordinates,
evaluated at {lean}`s`. -/
theorem steinbergTorus_conj_steinbergRootSubgroup (γ : Fin t.numRoots) (s : Fin t.rank → Aˣ)
    (u : A) :
    t.steinbergTorus ht A s * t.steinbergRootSubgroup ht A γ (ofAdd u) *
        (t.steinbergTorus ht A s)⁻¹ =
      t.steinbergRootSubgroup ht A γ
        (ofAdd ((torusCharacter s ((t.simplyConnectedRootDatum ht).root γ) : A) * u)) := by
  induction s using Pi.mulSingle_induction generalizing u with
  | one => simp
  | mul s s' hs hs' =>
    rw [map_mul, mul_inv_rev, torusCharacter_mul, Units.val_mul,
      mul_assoc ((torusCharacter s ((t.simplyConnectedRootDatum ht).root γ) : Aˣ) : A), ← hs,
      ← hs']
    group
  | mulSingle i x =>
    rw [steinbergTorus_mulSingle, steinbergCoroot_simpleIndex_conj_steinbergRootSubgroup,
      torusCharacter_mulSingle, ← RootPairing.root_coroot'_eq_pairing, coroot'_simpleIndex_apply]

/-- *The torus normalizes every root-set subgroup* $`\hat{U}_S` of Steinberg's presented group, over
every commutative ring. -/
theorem range_steinbergTorus_le_normalizer_steinbergSubsystemSubgroup (S : Set (Fin t.numRoots)) :
    (t.steinbergTorus ht A).range ≤
      Subgroup.normalizer (t.steinbergSubsystemSubgroup ht A S : Set _) := by
  have hS : t.steinbergSubsystemSubgroup ht A S =
      Subgroup.closure (⋃ γ ∈ S, ((t.steinbergRootSubgroup ht A γ).range : Set _)) := by
    simp_rw [Subgroup.closure_iUnion, Subgroup.closure_eq, steinbergSubsystemSubgroup_def]
  rw [hS]
  refine Subgroup.le_normalizer_closure_iff.mpr ?_
  rintro _ ⟨s, rfl⟩ _ hg
  obtain ⟨γ, hγ, a, rfl⟩ := Set.mem_iUnion₂.mp hg
  rw [← ofAdd_toAdd a, steinbergTorus_conj_steinbergRootSubgroup]
  exact Subgroup.subset_closure (Set.mem_iUnion₂.mpr ⟨γ, hγ, _, rfl⟩)

/-- *Steinberg's homomorphism carries the torus of $`\mathrm{St}` into the torus of every Chevalley
datum*: the point with parameter {lean}`s`, a character of the full weight lattice $`P`, goes to the
torus point of {name}`D` at the restriction of {lean}`s` to $`\Lambda(D)`. For $`G_{\mathrm{sc}}(t)`
the restriction is the identity
({name}`TauCeti.DynkinType.scChevalleyDatum_fullWeightTorusRestriction`). -/
@[simp]
theorem ChevalleyDatum.steinbergLift_steinbergTorus (D : ChevalleyDatum t ht)
    (s : Fin t.rank → Aˣ) :
    D.steinbergLift A (t.steinbergTorus ht A s) =
      D.torusPoints A (D.fullWeightTorusRestriction A s) := by
  induction s using Pi.mulSingle_induction with
  | one => simp
  | mul s s' hs hs' => rw [map_mul, map_mul, hs, hs', map_mul, map_mul]
  | mulSingle i x =>
    rw [steinbergTorus_mulSingle, ChevalleyDatum.steinbergLift_steinbergCoroot,
      ← ChevalleyDatum.simpleCorootPoints_eq_corootPoints,
      ChevalleyDatum.simpleCorootPoints_eq_torusPoints,
      ChevalleyDatum.simpleCorootParameter_eq_fullWeightTorusRestriction]

/-- *The torus of Steinberg's presented group is faithful*, over every commutative ring. -/
theorem steinbergTorus_injective : Function.Injective (t.steinbergTorus ht A) := fun s s' h =>
  (t.scChevalleyDatum ht).torusPoints_injective A (by
    simpa using congrArg ((t.scChevalleyDatum ht).steinbergLift A) h)

/-- *Steinberg's homomorphism is injective on the torus* of the presented group, over every
commutative ring. -/
theorem injOn_steinbergLift_range_steinbergTorus :
    Set.InjOn ((t.scChevalleyDatum ht).steinbergLift A) (t.steinbergTorus ht A).range := by
  rintro _ ⟨s, rfl⟩ _ ⟨s', rfl⟩ h
  simp only [ChevalleyDatum.steinbergLift_steinbergTorus,
    scChevalleyDatum_fullWeightTorusRestriction] at h
  rw [(t.scChevalleyDatum ht).torusPoints_injective A h]

end TauCeti.DynkinType
