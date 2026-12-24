/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Limits
public import TauCeti.CategoryTheory.Abelian.Tower.ImageTower
public import TauCeti.Examples.CategoryTheory.Preadditive.Tower.Lim
import TauCeti.NumberTheory.Padics.PadicInt.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Check: the terms of Boardman's sequence for the tower
$`\mathbb{Z} \leftarrow \mathbb{Z} \leftarrow \cdots` with transitions $`\times p`

Let $`p` be a prime and $`A` the tower $`\mathbb{Z} \leftarrow \mathbb{Z} \leftarrow \cdots` whose
transitions are multiplication by $`p`. Its transitions are injective, so
$`\operatorname{Im}^r A^s = p^r \mathbb{Z}` is isomorphic to $`A^{s+r}`, and the image tower at $`s`
is the tower $`A` itself. Hence

* $`Q^s = \lim_r \operatorname{Im}^r A^s = 0` and
  $`RQ^s = \lim^1_r \operatorname{Im}^r A^s \cong \mathbb{Z}_p / \mathbb{Z}`;
* the transition $`RQ^{s+1} \to RQ^s` is induced by multiplication by $`p`, and is an isomorphism,
  since multiplication by $`p` is bijective on $`\mathbb{Z}_p / \mathbb{Z}`;
* so Boardman's sequence $`0 \to \lim^1_s Q^s \to \lim^1_s A^s \to \lim_s RQ^s \to 0` has terms
  $`0`, $`\mathbb{Z}_p / \mathbb{Z}` and $`\mathbb{Z}_p / \mathbb{Z}`.
-/

public section

open CategoryTheory Limits Opposite

namespace TauCeti.Examples.BoardmanMultiplication

variable (p : ℕ)

/-- The tower $`\mathbb{Z} \leftarrow \mathbb{Z} \leftarrow \cdots` whose transitions are
multiplication by {lean}`p`. -/
noncomputable abbrev mulTower : ℕᵒᵖ ⥤ ModuleCat.{0} ℤ :=
  ModuleTower.multiplicationTower (p : ℤ)

/-- The composite transition $`A^k \longrightarrow A^n` of {lean}`mulTower p` is multiplication by
$`p^{k - n}`. -/
theorem mulTower_map_hom {n k : ℕ} (g : op k ⟶ op n) :
    ((mulTower p).map g).hom = LinearMap.toSpanSingleton ℤ ℤ ((p : ℤ) ^ (k - n)) :=
  (ModuleTower.map_hom_eq_transitionOfLE _ g).trans
    (ModuleTower.multiplicationTower_transitionOfLE _ _)

/-- Dropping the first {lean}`s` terms of {lean}`mulTower p` gives {lean}`mulTower p` back: the
composite transition $`A^{s+r} \longrightarrow A^{s+r'}` is multiplication by $`p^{r - r'}`, like
$`A^r \longrightarrow A^{r'}`. -/
noncomputable def towerShiftIso (s : ℕ) : (mulTower p).towerShift s ≅ mulTower p :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) fun {X Y} f ↦ by
    induction X with | op X => ?_
    induction Y with | op Y => ?_
    -- Every term of both towers is `ℤ`, but only after unfolding `multiplicationTower`, so `simp`
    -- cannot cancel the identity components: `change` drops them. The two sides are transitions
    -- out of `A^{s+X}` and out of `A^X`, so `mulTower_map_hom` computes each side separately, and
    -- the final `exact` identifies `A^{s+X}` with `A^X`, both `ℤ` by definition.
    change (mulTower p).map (homOfLE (Nat.add_le_add_left (leOfHom f.unop) s)).op =
      (mulTower p).map f
    refine ModuleCat.hom_ext ((mulTower_map_hom p _).trans ?_)
    rw [Nat.add_sub_add_left]
    exact (mulTower_map_hom p f).symm

/-- Under {name}`towerShiftIso`, the morphism of shifted towers given by the transitions is
multiplication by {lean}`p`. -/
theorem towerShiftMap_eq (s : ℕ) :
    (mulTower p).towerShiftMap s =
      (towerShiftIso p (s + 1)).hom ≫ ((p : ℤ) • 𝟙 (mulTower p)) ≫ (towerShiftIso p s).inv := by
  ext r : 2
  ext1
  refine LinearMap.ext_ring ?_
  rw [Functor.towerShiftMap_app]
  -- The components of `towerShiftIso` are identities, so the right side sends `1` to `p • 1`; as
  -- in `towerShiftIso`, `simp` cannot cancel them, so `change` states this. The transition on the
  -- left sends `1` to `1 • p`, which `simp` cannot evaluate for the same reason.
  change _ = (p : ℤ) • (1 : ℤ)
  simp only [mulTower_map_hom, Nat.succ_eq_add_one, Nat.add_right_comm s 1,
    Nat.add_sub_cancel_left, pow_one, Int.zsmul_eq_mul, mul_one]
  exact one_smul ℤ (p : ℤ)

variable [Fact p.Prime]

/-- The transitions of {lean}`mulTower p` are injective. -/
theorem mono_mulTower_map (n : ℕ) : Mono ((mulTower p).map (homOfLE (Nat.le_succ n)).op) := by
  rw [ModuleCat.mono_iff_ker_eq_bot, ← ModuleTower.transition_def,
    ModuleTower.multiplicationTower_transition]
  -- The terms of `mulTower p` are `ℤ` only after unfolding `multiplicationTower`, so
  -- `(M := ℤ)` is needed for `Module.IsTorsionFree ℤ ℤ` to be found.
  exact LinearMap.ker_toSpanSingleton (M := ℤ) ℤ
    (Int.natCast_ne_zero.2 (Fact.out : p.Prime).ne_zero)

/-- $`RQ^s = \lim^1_r \operatorname{Im}^r A^s \cong \mathbb{Z}_p / \mathbb{Z}` for the tower
{forward_lean}`A = mulTower p`. -/
noncomputable def boardmanRQObjIso (s : ℕ) :
    (mulTower p).boardmanRQ.obj (op s) ≅
      ModuleCat.of ℤ (ℤ_[p] ⧸ (Int.castAddHom ℤ_[p]).range) :=
  Functor.boardmanRQObjIsoOfMono (mono_mulTower_map p) s ≪≫
    Functor.towerLimOneMapIso (towerShiftIso p s) ≪≫
      TowerLimExamples.towerLimOneMultiplicationTowerIso p

/-- $`Q^s = \lim_r \operatorname{Im}^r A^s = 0` for the tower {forward_lean}`A = mulTower p`. -/
theorem isZero_boardmanQ_obj (s : ℕ) : IsZero ((mulTower p).boardmanQ.obj (op s)) :=
  (TowerLimExamples.isZero_towerLim_multiplicationTower p).of_iso
    (Functor.boardmanQObjIsoOfMono (mono_mulTower_map p) s ≪≫
      Functor.towerLimMapIso (towerShiftIso p s))

/-- Multiplication by {lean}`p` is an isomorphism of $`\lim^1` of {lean}`mulTower p`. -/
theorem isIso_zsmul_towerLimOne :
    IsIso ((p : ℤ) • 𝟙 (mulTower p).towerLimOne) := by
  let e := TowerLimExamples.towerLimOneMultiplicationTowerIso p
  have h : (p : ℤ) • 𝟙 (mulTower p).towerLimOne = e.hom ≫ ((p : ℤ) • 𝟙 _) ≫ e.inv := by
    simp
  have : IsIso ((p : ℤ) • 𝟙 (ModuleCat.of ℤ (ℤ_[p] ⧸ (Int.castAddHom ℤ_[p]).range))) :=
    (ConcreteCategory.isIso_iff_bijective _).2 PadicInt.bijective_zsmul_quotient_intCast_range
  rw [h]
  infer_instance

/-- The transitions $`RQ^{s+1} \to RQ^s` of the tower {forward_lean}`A = mulTower p` are
isomorphisms.
-/
theorem isIso_boardmanRQ_map (s : ℕ) :
    IsIso ((mulTower p).boardmanRQ.map (homOfLE (Nat.le_succ s)).op) := by
  have := isIso_zsmul_towerLimOne p
  rw [Functor.boardmanRQ_map_succ_eq_of_mono (mono_mulTower_map p), towerShiftMap_eq,
    Functor.towerLimOneMap_comp, Functor.towerLimOneMap_comp, Functor.towerLimOneMap_zsmul,
    Functor.towerLimOneMap_id]
  infer_instance

/-- $`\lim_s RQ^s \cong \mathbb{Z}_p / \mathbb{Z}` for the tower {forward_lean}`A = mulTower p`: the
transitions of $`RQ` are isomorphisms, so the projection $`\lim_s RQ^s \to RQ^0` is an isomorphism.
-/
noncomputable def boardmanRQTowerLimIso :
    (mulTower p).boardmanRQ.towerLim ≅ ModuleCat.of ℤ (ℤ_[p] ⧸ (Int.castAddHom ℤ_[p]).range) :=
  have := Functor.isIso_towerLimCone_π_app _ 0 fun m _ ↦ isIso_boardmanRQ_map p m
  asIso ((mulTower p).boardmanRQ.towerLimCone.π.app (op 0)) ≪≫ boardmanRQObjIso p 0

/-- The terms of Boardman's sequence $`0 \to \lim^1_s Q^s \to \lim^1_s A^s \to \lim_s RQ^s \to 0`
for the tower {forward_lean}`A = mulTower p` are $`0`, $`\mathbb{Z}_p / \mathbb{Z}` and
$`\mathbb{Z}_p / \mathbb{Z}`. -/
theorem boardman_mulTower :
    IsZero (mulTower p).boardmanQ.towerLimOne ∧
      Nonempty ((mulTower p).towerLimOne ≅
        ModuleCat.of ℤ (ℤ_[p] ⧸ (Int.castAddHom ℤ_[p]).range)) ∧
      Nonempty ((mulTower p).boardmanRQ.towerLim ≅
        ModuleCat.of ℤ (ℤ_[p] ⧸ (Int.castAddHom ℤ_[p]).range)) :=
  ⟨(Functor.isProZero_of_isZero (Functor.isZero _ fun s ↦
      isZero_boardmanQ_obj p s.unop)).isZero_towerLimOne,
    ⟨TowerLimExamples.towerLimOneMultiplicationTowerIso p⟩, ⟨boardmanRQTowerLimIso p⟩⟩

end TauCeti.Examples.BoardmanMultiplication
