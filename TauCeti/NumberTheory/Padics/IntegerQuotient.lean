/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import TauCeti.NumberTheory.Padics.Module
import TauCeti.Topology.Algebra.Module.Quotient
import scripts.DocRoles

set_option doc.verso true

/-!
# The discrete quotient $`\mathbb{Q}_p/\mathbb{Z}_p` and its character twists

The p-adic rationals modulo the p-adic integers, with the quotient topology, are discrete. For a
continuous character $`\chi : G \to \mathbb{Z}_p^x`, the twist
{forward}`TauCeti.PadicQuotientTwist` of $`\chi` is $`\mathbb{Q}_p/\mathbb{Z}_p` with $`g` acting by
multiplication by $`\chi g`, a discrete $`G`-module with continuous action. These are discrete
coefficients of p-adic twists, parallel to the finite levels
{name (scope := "TauCeti.Topology.Algebra.Group.Profinite.ProP.ZModTwist")}`TauCeti.ZModTwist`.

## Main definitions and results

* {forward}`TauCeti.discreteTopology_padicQuotient`: $`\mathbb{Q}_p/\mathbb{Z}_p` is discrete.
* {forward}`TauCeti.PadicQuotientTwist`: the character twist of $`\mathbb{Q}_p/\mathbb{Z}_p`, with
  {forward}`TauCeti.PadicQuotientTwist.equiv` its additive identification with
  $`\mathbb{Q}_p/\mathbb{Z}_p` and {forward}`TauCeti.PadicQuotientTwist.val_smul` the action;
  elements in the kernel of $`\chi` act trivially
  ({forward}`TauCeti.PadicQuotientTwist.smul_eq_self_of_apply_eq_one`).
-/

public section

namespace TauCeti

variable {p : ℕ} [Fact p.Prime]

local notation "D" => ℚ_[p] ⧸ (1 : Submodule ℤ_[p] ℚ_[p])

/-- The quotient $`\mathbb{Q}_p/\mathbb{Z}_p` is discrete in its quotient topology. -/
instance discreteTopology_padicQuotient : DiscreteTopology D := by
  apply Submodule.Quotient.discreteTopology_of_isOpen (1 : Submodule ℤ_[p] ℚ_[p])
  have heq : ((1 : Submodule ℤ_[p] ℚ_[p]) : Set ℚ_[p]) = Set.range ((↑) : ℤ_[p] → ℚ_[p]) := by
    ext x
    rw [SetLike.mem_coe, Submodule.mem_one, Set.mem_range]
    simp only [PadicInt.algebraMap_apply]
    -- Both sides are `∃ y, y.val = x`; they differ only in how the coercion `ℤ_[p] → ℚ_[p]`
    -- unfolds to `Subtype.val`.
    exact Iff.rfl
  rw [heq]
  exact PadicInt.isOpenEmbedding_coe.isOpen_range

variable {G : Type*} [Monoid G] [TopologicalSpace G]

/-- *The character twist of $`\mathbb{Q}_p/\mathbb{Z}_p`*: the additive group
$`\mathbb{Q}_p/\mathbb{Z}_p`, discrete, on which $`g` acts by multiplication by $`\chi g`. The
character is a parameter of the type so that the action can be an instance. -/
@[ext]
structure PadicQuotientTwist (χ : G →ₜ* ℤ_[p]ˣ) where
  /-- The underlying element of $`\mathbb{Q}_p/\mathbb{Z}_p`. -/
  val : D

namespace PadicQuotientTwist

variable (χ : G →ₜ* ℤ_[p]ˣ)

noncomputable instance : AddCommGroup (PadicQuotientTwist χ) :=
  Equiv.addCommGroup ⟨val, mk, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- The identification of the twist with $`\mathbb{Q}_p/\mathbb{Z}_p` as an additive group,
forgetting the action. -/
noncomputable def equiv : PadicQuotientTwist χ ≃+ D where
  toFun := val
  invFun := mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

@[simp] theorem equiv_apply (x : PadicQuotientTwist χ) : equiv χ x = x.val := (rfl)

@[simp] theorem equiv_symm_apply (x : D) : (equiv χ).symm x = ⟨x⟩ := (rfl)

@[simp] theorem val_zero : (0 : PadicQuotientTwist χ).val = 0 := (rfl)

@[simp] theorem val_add (x y : PadicQuotientTwist χ) : (x + y).val = x.val + y.val := (rfl)

@[simp] theorem val_neg (x : PadicQuotientTwist χ) : (-x).val = -x.val := (rfl)

@[simp] theorem val_sub (x y : PadicQuotientTwist χ) : (x - y).val = x.val - y.val := (rfl)

@[simp] theorem val_nsmul (k : ℕ) (x : PadicQuotientTwist χ) : (k • x).val = k • x.val :=
  map_nsmul (equiv χ) k x

@[simp] theorem val_zsmul (k : ℤ) (x : PadicQuotientTwist χ) : (k • x).val = k • x.val :=
  map_zsmul (equiv χ) k x

instance : TopologicalSpace (PadicQuotientTwist χ) := ⊥

instance : DiscreteTopology (PadicQuotientTwist χ) := ⟨rfl⟩

/-- {lean}`G` acts on the twist by multiplication by $`\chi g`. -/
noncomputable instance : SMul G (PadicQuotientTwist χ) where
  smul g x := ⟨(χ g : ℤ_[p]) • x.val⟩

@[simp]
theorem val_smul (g : G) (x : PadicQuotientTwist χ) : (g • x).val = (χ g : ℤ_[p]) • x.val :=
  (rfl)

variable {χ} in
/-- An element on which {lean}`χ` is trivial acts trivially on the twist. -/
theorem smul_eq_self_of_apply_eq_one {g : G} (h : χ g = 1) (x : PadicQuotientTwist χ) :
    g • x = x :=
  PadicQuotientTwist.ext (by rw [val_smul, h, Units.val_one, one_smul])

/-- The action of {lean}`G` on the twist through {lean}`χ` is distributive. -/
noncomputable instance : DistribMulAction G (PadicQuotientTwist χ) where
  one_smul x := PadicQuotientTwist.ext (by simp)
  mul_smul g h x := PadicQuotientTwist.ext (by simp [mul_smul])
  smul_zero g := PadicQuotientTwist.ext (by simp)
  smul_add g x y := PadicQuotientTwist.ext (by simp)

/-- The action of {lean}`G` on the discrete twist is continuous, because {lean}`χ` and the scalar
action of $`\mathbb{Z}_p` on $`\mathbb{Q}_p/\mathbb{Z}_p` are. -/
instance : ContinuousSMul G (PadicQuotientTwist χ) where
  continuous_smul :=
    (continuous_of_discreteTopology (f := fun y : D ↦ (⟨y⟩ : PadicQuotientTwist χ))).comp
      ((continuous_smul : Continuous fun q : ℤ_[p] × D ↦ q.1 • q.2).comp
        (((Units.continuous_val.comp χ.continuous).comp continuous_fst).prodMk
          ((continuous_of_discreteTopology (f := val)).comp continuous_snd)))

end PadicQuotientTwist

end TauCeti
