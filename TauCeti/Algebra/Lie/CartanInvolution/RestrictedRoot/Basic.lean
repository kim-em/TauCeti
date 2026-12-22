/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.CartanInvolution.Decomposition
public import TauCeti.Algebra.Lie.MaximalCommuting
public import TauCeti.Algebra.Lie.Weights.Eigenvector
public import TauCeti.LinearAlgebra.Eigenspace.JointEigenvector.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.Order.CompactlyGenerated.Basic
public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.RingTheory.Finiteness.Nilpotent
import TauCeti.Algebra.Lie.Basic
import TauCeti.Algebra.Module.Submodule.AddSubMem
import scripts.DocRoles

set_option doc.verso true

/-!
# Restricted root spaces and maximal abelian subspaces of $`\mathfrak{p}`

Let $`\mathfrak{a}` be a submodule of a Lie algebra $`L` and $`\lambda` a linear functional on
$`\mathfrak{a}`. The *restricted root space*
$`\mathfrak{g}_{\lambda} = \{x \mid [H, x] = \lambda(H) x \text{ for all } H \in \mathfrak{a}\}` is
the joint eigenspace of the operators $`\operatorname{ad}(H)`, $`H \in \mathfrak{a}`, and the
_restricted roots_ are the nonzero $`\lambda` with $`\mathfrak{g}_{\lambda} \ne 0`. The bracket
carries $`\mathfrak{g}_{\lambda} \times \mathfrak{g}_{\mu}` into $`\mathfrak{g}_{\lambda + \mu}`,
the Killing form pairs $`\mathfrak{g}_{\lambda}` with $`\mathfrak{g}_{\mu}` trivially unless
$`\lambda + \mu = 0`, and the restricted root spaces are independent, so a Noetherian $`L` has
finitely many restricted roots.

The main case is that of a Cartan involution $`\theta` of a real semisimple Lie algebra, with
$`\mathfrak{a}` a maximal abelian subspace of the $`-1`-eigenspace $`\mathfrak{p}` of $`\theta`. For
any automorphism $`\theta` and any $`\mathfrak{a} \subseteq \mathfrak{p}`, $`\theta` maps
$`\mathfrak{g}_{\lambda}` onto $`\mathfrak{g}_{-\lambda}`, so the restricted roots are symmetric
under negation, $`\lambda` and $`-\lambda` have the same multiplicity, and distinct restricted root
spaces are orthogonal for the twisted Killing form $`B_{\theta}`. For $`\mathfrak{a}` maximal
abelian in $`\mathfrak{p}`, $`\mathfrak{a}` is its own centralizer in $`\mathfrak{p}`, and, when
$`\theta` is an involution and $`2` is a unit, the centralizer $`\mathfrak{g}_0` of $`\mathfrak{a}`
is the sum of $`\mathfrak{a}` and its intersection $`\mathfrak{m}` with the fixed subalgebra
$`\mathfrak{k}` of $`\theta`. Every element of $`\mathfrak{p}` lies in a maximal abelian subspace of
$`\mathfrak{p}`, by Zorn's lemma.

## Main definitions

* {forward}`Submodule.restrictedRootSpace`: the restricted root space $`\mathfrak{g}_{\lambda}` of
  $`\mathfrak{a}`.
* {forward}`Submodule.restrictedRoots`: the set $`\Sigma` of restricted roots of $`\mathfrak{a}`.
* {forward}`LieEquiv.IsMaximalAbelianInP`: $`\mathfrak{a}` is maximal among the abelian subspaces of
  $`\mathfrak{p}`.

## Main results

* {forward}`Submodule.lie_mem_restrictedRootSpace`:
  $`[\mathfrak{g}_{\lambda}, \mathfrak{g}_{\mu}] \subseteq \mathfrak{g}_{\lambda + \mu}`.
* {forward}`Submodule.pow_ad_apply_mem_restrictedRootSpace`:
  $`(\operatorname{ad} x)^k \mathfrak{g}_{\nu} \subseteq \mathfrak{g}_{\nu + k\mu}` for
  $`x \in \mathfrak{g}_{\mu}`.
* {forward}`Submodule.mem_restrictedRootSpace_span_singleton_iff`: for a line
  $`\mathfrak{a} = R \cdot H`, $`x \in \mathfrak{g}_{\mu} \leftrightarrow [H, x] = \mu(H) x`.
* {forward}`Submodule.killingForm_eq_zero_of_mem_restrictedRootSpace`:
  $`B(\mathfrak{g}_{\lambda}, \mathfrak{g}_{\mu}) = 0` unless $`\lambda + \mu = 0`.
* {forward}`Submodule.iSupIndep_restrictedRootSpace`, {forward}`Submodule.finite_restrictedRoots`:
  the restricted root spaces are independent, and there are finitely many restricted roots.
* {forward}`Submodule.isNilpotent_ad_of_mem_restrictedRootSpace`: if the restricted root spaces span
  a Noetherian Lie algebra over a domain of characteristic zero, then $`\operatorname{ad}(x)` is
  nilpotent for $`x` in the restricted root space of a nonzero functional.
* {forward}`Submodule.exists_dual_eq_of_iInf_eigenspace_ne_bot`: a nonzero joint eigenspace of the
  operators $`\operatorname{ad}(H)`, $`H \in \mathfrak{a}`, has a linear eigenvalue function.
* {forward}`LieEquiv.map_restrictedRootSpace`:
  $`\theta \mathfrak{g}_{\lambda} = \mathfrak{g}_{-\lambda}` for
  $`\mathfrak{a} \subseteq \mathfrak{p}`, so that
  $`-\lambda \in \Sigma \leftrightarrow \lambda \in \Sigma`
  ({forward}`LieEquiv.neg_mem_restrictedRoots_iff`) and $`m_{-\lambda} = m_{\lambda}`
  ({forward}`LieEquiv.finrank_restrictedRootSpace_neg`).
* {forward}`LieEquiv.twistedKillingForm_eq_zero_of_mem_restrictedRootSpace`: distinct restricted
  root spaces are $`B_{\theta}`-orthogonal.
* {forward}`LieEquiv.exists_isMaximalAbelianInP_mem`: every element of $`\mathfrak{p}` lies in a
  maximal abelian subspace of $`\mathfrak{p}`.
* {forward}`LieEquiv.IsMaximalAbelianInP.restrictedRootSpace_zero_inf_cartanP`: $`\mathfrak{a}` is
  its own centralizer in $`\mathfrak{p}`.
* {forward}`LieEquiv.IsMaximalAbelianInP.restrictedRootSpace_zero_eq_sup`:
  $`\mathfrak{g}_0 = \mathfrak{m} + \mathfrak{a}` with
  $`\mathfrak{m} = \mathfrak{g}_0 \cap \mathfrak{k}`.
* {forward}`LieEquiv.IsMaximalAbelianInP.restrictedRootSpace_zero_eq_iff`:
  $`\mathfrak{g}_0 = \mathfrak{a}` exactly when $`\mathfrak{m} = 0`.
* {forward}`LieEquiv.IsMaximalAbelianInP.map`: the image of a maximal abelian subspace of
  $`\mathfrak{p}` under an isomorphism $`e` is maximal abelian in the $`\mathfrak{p}` of
  $`e \circ \theta \circ e^{-1}`.
* {forward}`LieEquiv.isMaximalAbelianInP_of_ker_ad_inf_cartanP_le`: an abelian subspace of
  $`\mathfrak{p}` containing the centralizer $`Z_{\mathfrak{p}}(H)` of one of its elements $`H` is
  maximal abelian.
* {forward}`LieEquiv.IsMaximalAbelianInP.eq_of_ker_ad_inf_cartanP_le`: a maximal abelian subspace
  $`\mathfrak{b}` of $`\mathfrak{p}` containing $`H` lies in, hence equals, any maximal abelian
  $`\mathfrak{a} \supseteq Z_{\mathfrak{p}}(H)`.
* {forward}`LieEquiv.IsMaximalAbelianInP.map_eq_of_apply_mem`: an isomorphism carrying $`H'` with
  $`Z_{\mathfrak{p}}(H') \subseteq \mathfrak{a}'` into a maximal abelian subspace $`\mathfrak{a}`
  carries $`\mathfrak{a}'` onto $`\mathfrak{a}`.

## References

* A. W. Knapp, _Lie Groups Beyond an Introduction_, 2nd ed., Chapter VI, §4.
* S. Helgason, _Differential Geometry, Lie Groups, and Symmetric Spaces_, Chapter VII, §2.
-/

public section

open LieAlgebra LieModule Module

namespace Submodule

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

/-! ### Restricted root spaces -/

/-- The restricted root space
$`\mathfrak{g}_{\lambda} = \{x \mid [H, x] = \lambda(H) x \text{ for all } H \in \mathfrak{a}\}` of
a submodule {lean}`𝔞` of a Lie algebra, for a linear functional $`\lambda` on {lean}`𝔞`: the joint
eigenspace of the operators {forward_lean}`ad H`, $`H \in \mathfrak{a}`, with eigenvalues
$`\lambda(H)`. -/
def restrictedRootSpace (𝔞 : Submodule R L) (μ : Dual R 𝔞) : Submodule R L :=
  ⨅ H : 𝔞, End.eigenspace (ad R L H) (μ H)

/-- The restricted roots of a submodule {lean}`𝔞` of a Lie algebra: the nonzero linear functionals
$`\lambda` on {lean}`𝔞` whose restricted root space $`\mathfrak{g}_{\lambda}` is nonzero. -/
def restrictedRoots (𝔞 : Submodule R L) : Set (Dual R 𝔞) :=
  {μ | μ ≠ 0 ∧ 𝔞.restrictedRootSpace μ ≠ ⊥}

variable {𝔞 : Submodule R L} {μ ν : Dual R 𝔞} {x y : L}

/-- The restricted root space $`\mathfrak{g}_{\lambda}` is the intersection of the eigenspaces of
the {forward_lean}`ad H`, $`H \in \mathfrak{a}`, with eigenvalues $`\lambda(H)`. -/
theorem restrictedRootSpace_eq_iInf :
    𝔞.restrictedRootSpace μ = ⨅ H : 𝔞, End.eigenspace (ad R L H) (μ H) := by
  rw [restrictedRootSpace]

@[simp]
theorem mem_restrictedRootSpace :
    x ∈ 𝔞.restrictedRootSpace μ ↔ ∀ H : 𝔞, ⁅(H : L), x⁆ = μ H • x := by
  simp [restrictedRootSpace]

@[simp]
theorem mem_restrictedRoots : μ ∈ 𝔞.restrictedRoots ↔ μ ≠ 0 ∧ 𝔞.restrictedRootSpace μ ≠ ⊥ :=
  Iff.rfl

/-- The restricted root space $`\mathfrak{g}_0` is the centralizer of {lean}`𝔞`. -/
theorem mem_restrictedRootSpace_zero :
    x ∈ 𝔞.restrictedRootSpace 0 ↔ ∀ H : 𝔞, ⁅(H : L), x⁆ = 0 := by
  simp [mem_restrictedRootSpace]

/-- For a line $`\mathfrak{a} = R \cdot H`, membership in $`\mathfrak{g}_{\mu}` is the single
eigenvector equation $`[H, x] = \mu(H) x`. -/
theorem mem_restrictedRootSpace_span_singleton_iff {H : L} {μ : Dual R (R ∙ H)} :
    x ∈ (R ∙ H).restrictedRootSpace μ ↔ ⁅H, x⁆ = μ ⟨H, mem_span_singleton_self H⟩ • x := by
  refine ⟨fun h ↦ mem_restrictedRootSpace.mp h ⟨H, mem_span_singleton_self H⟩, fun h ↦ ?_⟩
  refine mem_restrictedRootSpace.mpr fun ⟨y, hy⟩ ↦ ?_
  obtain ⟨c, rfl⟩ := mem_span_singleton.mp hy
  rw [← SetLike.mk_smul_mk (r := c) (hx := mem_span_singleton_self H), map_smul, smul_eq_mul,
    mul_smul, ← h, coe_smul, smul_lie]

/-- An abelian submodule {lean}`𝔞` lies in its centralizer $`\mathfrak{g}_0`. -/
theorem le_restrictedRootSpace_zero (h𝔞 : ∀ x ∈ 𝔞, ∀ y ∈ 𝔞, ⁅x, y⁆ = 0) :
    𝔞 ≤ 𝔞.restrictedRootSpace 0 :=
  fun x hx ↦ mem_restrictedRootSpace_zero.mpr fun H ↦ h𝔞 H H.property x hx

/-- The bracket carries $`\mathfrak{g}_{\lambda} \times \mathfrak{g}_{\mu}` into
$`\mathfrak{g}_{\lambda + \mu}`. -/
theorem lie_mem_restrictedRootSpace (hx : x ∈ 𝔞.restrictedRootSpace μ)
    (hy : y ∈ 𝔞.restrictedRootSpace ν) : ⁅x, y⁆ ∈ 𝔞.restrictedRootSpace (μ + ν) := by
  rw [restrictedRootSpace_eq_iInf] at hx hy ⊢
  rw [ad_eq_toEnd] at hy ⊢
  simp only [LinearMap.add_apply]
  exact TauCeti.lie_mem_iInf_eigenspace_toEnd_add (H := ((↑) : 𝔞 → L)) hx hy

/-- The powers of {forward_lean}`ad x` for $`x \in \mathfrak{g}_{\mu}` carry $`\mathfrak{g}_{\nu}`
into $`\mathfrak{g}_{\nu + k\mu}`. Analogue of Mathlib's {name}`LieAlgebra.toEnd_pow_apply_mem` for
root spaces of a Cartan subalgebra. -/
theorem pow_ad_apply_mem_restrictedRootSpace (hx : x ∈ 𝔞.restrictedRootSpace μ) (k : ℕ)
    (hy : y ∈ 𝔞.restrictedRootSpace ν) :
    ((ad R L x) ^ k) y ∈ 𝔞.restrictedRootSpace (ν + k • μ) := by
  induction k with
  | zero => simpa using hy
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, ad_apply]
    convert lie_mem_restrictedRootSpace hx ih using 2
    rw [succ_nsmul]
    abel

/-- The Killing form pairs $`\mathfrak{g}_{\lambda}` and $`\mathfrak{g}_{\mu}` trivially unless
$`\lambda + \mu = 0`. -/
theorem killingForm_eq_zero_of_mem_restrictedRootSpace [NoZeroDivisors R]
    (hx : x ∈ 𝔞.restrictedRootSpace μ) (hy : y ∈ 𝔞.restrictedRootSpace ν) (h : μ + ν ≠ 0) :
    killingForm R L x y = 0 := by
  obtain ⟨H, hH⟩ := not_forall.mp fun h' ↦ h (LinearMap.ext h')
  rw [mem_restrictedRootSpace] at hx hy
  have key : (μ + ν) H * killingForm R L x y = 0 := by
    have := traceForm_apply_lie_apply' R L L (H : L) x y
    rw [hx, hy] at this
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at this
    rw [LinearMap.add_apply, killingForm]
    linear_combination this
  exact (mul_eq_zero.mp key).resolve_left hH

/-- The restricted root spaces of {lean}`𝔞` are independent. -/
theorem iSupIndep_restrictedRootSpace [IsDomain R] [IsTorsionFree R L] :
    iSupIndep 𝔞.restrictedRootSpace := by
  have h𝔤 : 𝔞.restrictedRootSpace =
      (fun χ : 𝔞 → R ↦ ⨅ H : 𝔞, End.eigenspace (ad R L H) (χ H)) ∘ (⇑) :=
    funext fun _ ↦ restrictedRootSpace_eq_iInf
  rw [h𝔤]
  exact (TauCeti.iSupIndep_iInf_eigenspace fun H : 𝔞 ↦ ad R L H).comp DFunLike.coe_injective

/-- *Eigenvalue functions of {lean}`ad 𝔞` are linear.* If the joint eigenspace of the operators
{forward_lean}`ad H`, $`H \in \mathfrak{a}`, for eigenvalues $`\chi H` is nonzero, then {lean}`χ` is
a linear functional on {lean}`𝔞`. -/
theorem exists_dual_eq_of_iInf_eigenspace_ne_bot [IsDomain R] [IsTorsionFree R L] {χ : 𝔞 → R}
    (hχ : ⨅ H : 𝔞, End.eigenspace (ad R L H) (χ H) ≠ ⊥) : ∃ μ : Dual R 𝔞, ⇑μ = χ := by
  obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).mp hχ
  have hH (H : 𝔞) : ⁅(H : L), x⁆ = χ H • x := by
    simpa using (Submodule.mem_iInf _).mp hx H
  have hcancel {a b : R} (h : a • x = b • x) : a = b :=
    smul_left_injective R hx0 h
  refine ⟨{ toFun := χ, map_add' := fun H H' ↦ hcancel ?_, map_smul' := fun c H ↦ hcancel ?_ },
    rfl⟩
  · rw [add_smul, ← hH, ← hH, ← hH, coe_add, add_lie]
  · rw [smul_eq_mul, RingHom.id_apply, mul_smul, ← hH, ← hH, coe_smul, smul_lie]

/-- A Noetherian Lie algebra has finitely many restricted roots for each submodule {lean}`𝔞`. -/
theorem finite_restrictedRoots [IsDomain R] [IsTorsionFree R L] [IsNoetherian R L] :
    𝔞.restrictedRoots.Finite :=
  (finite_ne_bot_of_iSupIndep iSupIndep_restrictedRootSpace).subset fun _ hμ ↦ hμ.2

/-- *{forward_lean}`ad x` is nilpotent on a nonzero restricted root space.* If the restricted root
spaces of {lean}`𝔞` span a Noetherian Lie algebra over a domain of characteristic zero, and
$`x \in \mathfrak{g}_{\mu}` with $`\mu \ne 0`, then {forward_lean}`ad x` is nilpotent: $`(ad x)^k`
carries $`\mathfrak{g}_{\nu}` into $`\mathfrak{g}_{\nu + k\mu}`, and only finitely many restricted
root spaces are nonzero. Adapted from Mathlib's {name}`LieModule.isNilpotent_toEnd_of_mem_rootSpace`
for root spaces of a Cartan subalgebra. -/
theorem isNilpotent_ad_of_mem_restrictedRootSpace [IsDomain R] [CharZero R] [IsTorsionFree R L]
    [IsNoetherian R L] (hspan : ⨆ ν : Dual R 𝔞, 𝔞.restrictedRootSpace ν = ⊤) (hμ : μ ≠ 0)
    (hx : x ∈ 𝔞.restrictedRootSpace μ) : IsNilpotent (ad R L x) := by
  have hfin : {ν : Dual R 𝔞 | 𝔞.restrictedRootSpace ν ≠ ⊥}.Finite :=
    finite_ne_bot_of_iSupIndep iSupIndep_restrictedRootSpace
  obtain ⟨H, hH⟩ := not_forall.mp fun h ↦ hμ (LinearMap.ext h)
  have hone (ν : Dual R 𝔞) {z : L} (hz : z ∈ 𝔞.restrictedRootSpace ν) :
      ∃ k, ((ad R L x) ^ k) z = 0 := by
    have hinj : Function.Injective fun k : ℕ ↦ ν + k • μ := fun k l hkl ↦ by
      have h := LinearMap.congr_fun (add_left_cancel hkl) H
      simp only [LinearMap.smul_apply, nsmul_eq_mul] at h
      exact_mod_cast mul_right_cancel₀ hH h
    obtain ⟨k, hk⟩ : ∃ k : ℕ, 𝔞.restrictedRootSpace (ν + k • μ) = ⊥ := by
      by_contra! h
      exact Set.infinite_of_injective_forall_mem hinj h hfin
    exact ⟨k, (Submodule.eq_bot_iff _).mp hk _ (pow_ad_apply_mem_restrictedRootSpace hx k hz)⟩
  refine End.isNilpotent_iff_of_finite.mpr fun y ↦ ?_
  have hy : y ∈ ⨆ ν : Dual R 𝔞, 𝔞.restrictedRootSpace ν := hspan ▸ mem_top
  refine iSup_induction _ (motive := fun y ↦ ∃ k, ((ad R L x) ^ k) y = 0) hy hone
    ⟨0, map_zero _⟩ fun z w ⟨a, ha⟩ ⟨b, hb⟩ ↦ ⟨max a b, ?_⟩
  rw [map_add, End.pow_map_zero_of_le (le_max_left a b) ha,
    End.pow_map_zero_of_le (le_max_right a b) hb, add_zero]

/-- The zero subspace has the whole Lie algebra as its only restricted root space. -/
@[simp]
theorem restrictedRootSpace_bot (μ : Dual R (⊥ : Submodule R L)) :
    (⊥ : Submodule R L).restrictedRootSpace μ = ⊤ :=
  eq_top_iff.mpr fun x _ ↦ mem_restrictedRootSpace.mpr fun H ↦ by
    simp [Subsingleton.elim H 0]

/-- The zero subspace has no restricted roots. -/
@[simp]
theorem restrictedRoots_bot : (⊥ : Submodule R L).restrictedRoots = ∅ :=
  Set.eq_empty_of_forall_notMem fun μ hμ ↦ hμ.1 (Subsingleton.elim μ 0)

end Submodule

namespace LieEquiv

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] {θ : L ≃ₗ⁅R⁆ L}
  {𝔞 : Submodule R L} {μ ν : Dual R 𝔞} {x y : L}

open Submodule

/-! ### Restricted root spaces of a subspace of $`\mathfrak{p}` -/

/-- For $`\mathfrak{a} \subseteq \mathfrak{p}`, an automorphism {lean}`θ` maps
$`\mathfrak{g}_{\lambda}` into $`\mathfrak{g}_{-\lambda}`.
-/
theorem apply_mem_restrictedRootSpace_neg (h𝔞 : 𝔞 ≤ θ.cartanP)
    (hx : x ∈ 𝔞.restrictedRootSpace μ) : θ x ∈ 𝔞.restrictedRootSpace (-μ) := by
  rw [mem_restrictedRootSpace] at hx ⊢
  intro H
  have h := congrArg θ (hx H)
  rw [map_lie, mem_cartanP.mp (h𝔞 H.property), neg_lie, map_smul] at h
  rw [LinearMap.neg_apply, neg_smul, ← h, neg_neg]

/-- For $`\mathfrak{a} \subseteq \mathfrak{p}`, an automorphism {lean}`θ` maps
$`\mathfrak{g}_{\lambda}` onto $`\mathfrak{g}_{-\lambda}`.
-/
theorem map_restrictedRootSpace (h𝔞 : 𝔞 ≤ θ.cartanP) (μ : Dual R 𝔞) :
    (𝔞.restrictedRootSpace μ).map (θ : L →ₗ[R] L) = 𝔞.restrictedRootSpace (-μ) := by
  refine le_antisymm (map_le_iff_le_comap.mpr fun x hx ↦ apply_mem_restrictedRootSpace_neg h𝔞 hx)
    fun y hy ↦ ⟨θ.symm y, ?_, θ.apply_symm_apply y⟩
  simpa using apply_mem_restrictedRootSpace_neg (θ := θ.symm) (cartanP_symm θ ▸ h𝔞) hy

/-- For $`\mathfrak{a} \subseteq \mathfrak{p}`, $`-\lambda` is a restricted root exactly when
$`\lambda` is. -/
theorem neg_mem_restrictedRoots_iff (h𝔞 : 𝔞 ≤ θ.cartanP) :
    -μ ∈ 𝔞.restrictedRoots ↔ μ ∈ 𝔞.restrictedRoots := by
  simp only [mem_restrictedRoots, ne_eq, neg_eq_zero, ← map_restrictedRootSpace h𝔞,
    Submodule.map_eq_bot_iff]

/-- For $`\mathfrak{a} \subseteq \mathfrak{p}`, the restricted roots $`\lambda` and $`-\lambda` have
the same multiplicity. -/
theorem finrank_restrictedRootSpace_neg (h𝔞 : 𝔞 ≤ θ.cartanP) (μ : Dual R 𝔞) :
    finrank R (𝔞.restrictedRootSpace (-μ)) = finrank R (𝔞.restrictedRootSpace μ) := by
  rw [← map_restrictedRootSpace h𝔞]
  exact θ.toLinearEquiv.finrank_map_eq _

/-- For $`\mathfrak{a} \subseteq \mathfrak{p}`, distinct restricted root spaces are orthogonal for
the twisted Killing form $`B_{\theta}(x, y) = -B(x, \theta y)`. -/
theorem twistedKillingForm_eq_zero_of_mem_restrictedRootSpace [NoZeroDivisors R]
    (h𝔞 : 𝔞 ≤ θ.cartanP) (hx : x ∈ 𝔞.restrictedRootSpace μ) (hy : y ∈ 𝔞.restrictedRootSpace ν)
    (h : μ ≠ ν) : θ.twistedKillingForm x y = 0 := by
  rw [twistedKillingForm_apply, neg_eq_zero]
  exact killingForm_eq_zero_of_mem_restrictedRootSpace hx
    (apply_mem_restrictedRootSpace_neg h𝔞 hy) (by rwa [← sub_eq_add_neg, sub_ne_zero])

/-! ### Maximal abelian subspaces of $`\mathfrak{p}` -/

variable (θ) in
/-- A maximal abelian subspace of $`\mathfrak{p}`: a submodule {lean}`𝔞` of the $`-1`-eigenspace
$`\mathfrak{p}` of {lean}`θ` on which the bracket vanishes, maximal under inclusion among such
submodules ({name}`Submodule.IsMaximalAbelianIn` for $`S = \mathfrak{p}`). -/
def IsMaximalAbelianInP (𝔞 : Submodule R L) : Prop :=
  𝔞.IsMaximalAbelianIn θ.cartanP

/-- {name}`IsMaximalAbelianInP` is {name}`Submodule.IsMaximalAbelianIn` for $`S = \mathfrak{p}`. -/
theorem isMaximalAbelianInP_iff_isMaximalAbelianIn :
    θ.IsMaximalAbelianInP 𝔞 ↔ 𝔞.IsMaximalAbelianIn θ.cartanP :=
  Iff.rfl

namespace IsMaximalAbelianInP

theorem le_cartanP (h𝔞 : θ.IsMaximalAbelianInP 𝔞) : 𝔞 ≤ θ.cartanP :=
  (isMaximalAbelianInP_iff_isMaximalAbelianIn.mp h𝔞).le

theorem lie_eq_zero (h𝔞 : θ.IsMaximalAbelianInP 𝔞) (hx : x ∈ 𝔞) (hy : y ∈ 𝔞) : ⁅x, y⁆ = 0 :=
  (isMaximalAbelianInP_iff_isMaximalAbelianIn.mp h𝔞).lie_eq_zero hx hy

/-- A maximal abelian subspace {lean}`𝔞` of $`\mathfrak{p}` lies in its centralizer
$`\mathfrak{g}_0`. -/
theorem le_restrictedRootSpace_zero (h𝔞 : θ.IsMaximalAbelianInP 𝔞) :
    𝔞 ≤ 𝔞.restrictedRootSpace 0 :=
  Submodule.le_restrictedRootSpace_zero fun _ hx _ hy ↦ h𝔞.lie_eq_zero hx hy

/-- A maximal abelian subspace {lean}`𝔞` of $`\mathfrak{p}` is its own centralizer in
$`\mathfrak{p}`: $`\mathfrak{g}_0 \cap \mathfrak{p} = \mathfrak{a}`. -/
theorem restrictedRootSpace_zero_inf_cartanP (h𝔞 : θ.IsMaximalAbelianInP 𝔞) :
    𝔞.restrictedRootSpace 0 ⊓ θ.cartanP = 𝔞 := by
  refine le_antisymm (fun x ⟨hx0, hxp⟩ ↦ ?_) (le_inf h𝔞.le_restrictedRootSpace_zero h𝔞.le_cartanP)
  exact (isMaximalAbelianInP_iff_isMaximalAbelianIn.mp h𝔞).mem_of_forall_lie_eq_zero hxp
    fun t ht ↦ mem_restrictedRootSpace_zero.mp hx0 ⟨t, ht⟩

/-- The centralizer $`\mathfrak{g}_0` of a maximal abelian subspace {lean}`𝔞` of $`\mathfrak{p}` is
the sum of {lean}`𝔞` and $`\mathfrak{m} = \mathfrak{g}_0 \cap \mathfrak{k}`, for an involution when
$`2` is a unit. This states only the sum; that it is direct, as
$`\mathfrak{a} \subseteq \mathfrak{p}` and $`\mathfrak{k}` and $`\mathfrak{p}` are complementary
({name}`LieEquiv.isCompl_fixedSubalgebra_cartanP`), is not stated as a lemma. For
$`\mathfrak{g}_0 = \mathfrak{a}` exactly when $`\mathfrak{m} = 0`, see
{forward}`LieEquiv.IsMaximalAbelianInP.restrictedRootSpace_zero_eq_iff`. -/
theorem restrictedRootSpace_zero_eq_sup (h2 : IsUnit (2 : R)) (hθ : Function.Involutive θ)
    (h𝔞 : θ.IsMaximalAbelianInP 𝔞) :
    𝔞.restrictedRootSpace 0 =
      𝔞.restrictedRootSpace 0 ⊓ θ.toLieHom.fixedSubalgebra.toSubmodule ⊔ 𝔞 := by
  refine le_antisymm (fun x hx ↦ ?_) (sup_le inf_le_left h𝔞.le_restrictedRootSpace_zero)
  have hθx : θ x ∈ 𝔞.restrictedRootSpace 0 := by
    simpa using apply_mem_restrictedRootSpace_neg h𝔞.le_cartanP hx
  -- `x + θ x` is the `𝔨`-component and `x - θ x` the `𝔭`-component of `2 x`.
  refine Submodule.mem_of_add_mem_of_sub_mem h2
    (mem_sup_left ⟨add_mem hx hθx, add_apply_mem_fixedSubalgebra hθ x⟩) (mem_sup_right ?_)
  rw [← h𝔞.restrictedRootSpace_zero_inf_cartanP]
  exact ⟨sub_mem hx hθx, sub_apply_mem_cartanP hθ x⟩

/-- *$`\mathfrak{g}_0 = \mathfrak{a}` exactly when $`\mathfrak{m} = 0`*: the centralizer of a
maximal abelian subspace {lean}`𝔞` of $`\mathfrak{p}` is {lean}`𝔞` itself exactly when
$`\mathfrak{m} = \mathfrak{g}_0 \cap \mathfrak{k}` vanishes. -/
theorem restrictedRootSpace_zero_eq_iff (h2 : IsUnit (2 : R)) (hθ : Function.Involutive θ)
    (h𝔞 : θ.IsMaximalAbelianInP 𝔞) :
    𝔞.restrictedRootSpace 0 = 𝔞 ↔
      𝔞.restrictedRootSpace 0 ⊓ θ.toLieHom.fixedSubalgebra.toSubmodule = ⊥ := by
  constructor
  · intro h
    rw [h, eq_bot_iff]
    refine le_trans (inf_le_inf_right _ h𝔞.le_cartanP) ?_
    rw [inf_comm]
    exact (θ.isCompl_fixedSubalgebra_cartanP h2 hθ).disjoint.le_bot
  · intro h
    rw [h𝔞.restrictedRootSpace_zero_eq_sup h2 hθ, h, bot_sup_eq]

variable {L' : Type*} [LieRing L'] [LieAlgebra R L'] in
/-- The image under {lean}`e` of a maximal abelian subspace of the $`-1`-eigenspace of {lean}`θ` is
a maximal abelian subspace of the $`-1`-eigenspace of $`e \circ \theta \circ e^{-1}`. -/
theorem map (h𝔞 : θ.IsMaximalAbelianInP 𝔞) (e : L ≃ₗ⁅R⁆ L') :
    (e.conj θ).IsMaximalAbelianInP (𝔞.map (e.toLinearEquiv : L →ₗ[R] L')) := by
  set f := e.toLinearEquiv
  have hmap (𝔟 : Submodule R L') : (𝔟.map (f.symm : L' →ₗ[R] L)).map (f : L →ₗ[R] L') = 𝔟 :=
    (map_symm_eq_iff f).mp rfl
  refine isMaximalAbelianInP_iff_isMaximalAbelianIn.mpr <| .mk ?_ ?_ fun 𝔟 h𝔟p h𝔟ab hle ↦ ?_
  · rw [cartanP_conj]
    exact map_mono h𝔞.le_cartanP
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    simp [f, ← LieEquiv.map_lie, h𝔞.lie_eq_zero hx hy]
  · -- Pull `𝔟` back along `e`, where maximality of `𝔞` applies.
    rw [← hmap 𝔟] at hle h𝔟p h𝔟ab ⊢
    rw [map_le_map_iff_of_injective f.injective] at hle
    rw [cartanP_conj, map_le_map_iff_of_injective f.injective] at h𝔟p
    refine map_mono ((isMaximalAbelianInP_iff_isMaximalAbelianIn.mp h𝔞).le_of_ge h𝔟p
      (fun x hx y hy ↦ ?_) hle)
    have := h𝔟ab (f x) (mem_map_of_mem hx) (f y) (mem_map_of_mem hy)
    simpa [f, ← LieEquiv.map_lie] using this

end IsMaximalAbelianInP

/-! ### Centralizers of elements and maximal abelian subspaces of $`\mathfrak{p}` -/

section Centralizer

variable {𝔟 : Submodule R L} {H : L}

/-- An abelian subspace of $`\mathfrak{p}` lies in the centralizer in $`\mathfrak{p}` of each of its
elements. -/
private theorem le_ker_ad_inf_cartanP (h𝔟 : 𝔟 ≤ θ.cartanP) (hab : ∀ x ∈ 𝔟, ∀ y ∈ 𝔟, ⁅x, y⁆ = 0)
    (hH : H ∈ 𝔟) : 𝔟 ≤ LinearMap.ker (ad R L H) ⊓ θ.cartanP :=
  fun _ hx ↦ ⟨LinearMap.mem_ker.mpr (hab H hH _ hx), h𝔟 hx⟩

/-- An abelian subspace {lean}`𝔞` of $`\mathfrak{p}` that contains the centralizer
$`Z_{\mathfrak{p}}(H)` of one of its elements {lean}`H` is maximal abelian in $`\mathfrak{p}`. -/
theorem isMaximalAbelianInP_of_ker_ad_inf_cartanP_le (h𝔞 : 𝔞 ≤ θ.cartanP)
    (hab : ∀ x ∈ 𝔞, ∀ y ∈ 𝔞, ⁅x, y⁆ = 0) (hH𝔞 : H ∈ 𝔞)
    (hH : LinearMap.ker (ad R L H) ⊓ θ.cartanP ≤ 𝔞) : θ.IsMaximalAbelianInP 𝔞 :=
  isMaximalAbelianInP_iff_isMaximalAbelianIn.mpr <| .mk h𝔞 hab
    fun _ h𝔟 h𝔟ab h𝔞𝔟 ↦ (le_ker_ad_inf_cartanP h𝔟 h𝔟ab (h𝔞𝔟 hH𝔞)).trans hH

/-- *Uniqueness of the maximal abelian subspace through {lean}`H`.* If a maximal abelian subspace
{lean}`𝔞` of $`\mathfrak{p}` contains the centralizer $`Z_{\mathfrak{p}}(H)`, then every maximal
abelian subspace of $`\mathfrak{p}` containing {lean}`H` equals {lean}`𝔞`. -/
theorem IsMaximalAbelianInP.eq_of_ker_ad_inf_cartanP_le (h𝔞 : θ.IsMaximalAbelianInP 𝔞)
    (h𝔟 : θ.IsMaximalAbelianInP 𝔟) (hH𝔟 : H ∈ 𝔟)
    (hH : LinearMap.ker (ad R L H) ⊓ θ.cartanP ≤ 𝔞) : 𝔟 = 𝔞 := by
  have h𝔟𝔞 : 𝔟 ≤ 𝔞 :=
    (le_ker_ad_inf_cartanP h𝔟.le_cartanP (fun _ hx _ hy ↦ h𝔟.lie_eq_zero hx hy) hH𝔟).trans hH
  exact le_antisymm h𝔟𝔞
    ((isMaximalAbelianInP_iff_isMaximalAbelianIn.mp h𝔟).le_of_ge h𝔞.le_cartanP
      (fun _ hx _ hy ↦ h𝔞.lie_eq_zero hx hy) h𝔟𝔞)

variable {L' : Type*} [LieRing L'] [LieAlgebra R L'] in
/-- *Conjugating maximal abelian subspaces through a regular element.* Let {lean}`𝔞` be a maximal
abelian subspace of $`\mathfrak{p}` and {lean}`H` an element whose centralizer
$`Z_{\mathfrak{p}}(H)` lies in {lean}`𝔞`. If an isomorphism {lean}`e` carries {lean}`H` into a
maximal abelian subspace {lean}`𝔟` of the $`-1`-eigenspace of $`e \circ \theta \circ e^{-1}`, then
{lean}`e` carries {lean}`𝔞` onto {lean}`𝔟`. For an automorphism {lean}`e` commuting with {lean}`θ`
this says that $`e \mathfrak{a} = \mathfrak{b}` as soon as {lean}`e H ∈ 𝔟`. -/
theorem IsMaximalAbelianInP.map_eq_of_apply_mem (h𝔞 : θ.IsMaximalAbelianInP 𝔞)
    (hH : LinearMap.ker (ad R L H) ⊓ θ.cartanP ≤ 𝔞) (e : L ≃ₗ⁅R⁆ L') {𝔟 : Submodule R L'}
    (h𝔟 : (e.conj θ).IsMaximalAbelianInP 𝔟) (he : e H ∈ 𝔟) :
    𝔞.map (e.toLinearEquiv : L →ₗ[R] L') = 𝔟 := by
  refine ((h𝔞.map e).eq_of_ker_ad_inf_cartanP_le h𝔟 he ?_).symm
  rw [e.ker_ad_apply, cartanP_conj, ← map_inf _ e.toLinearEquiv.injective]
  exact map_mono hH

end Centralizer

/-- The zero subspace is maximal abelian in $`\mathfrak{p}` exactly when $`\mathfrak{p} = 0`. -/
theorem isMaximalAbelianInP_bot_iff : θ.IsMaximalAbelianInP ⊥ ↔ θ.cartanP = ⊥ := by
  refine ⟨fun h ↦ by simpa using h.restrictedRootSpace_zero_inf_cartanP, fun h ↦ ?_⟩
  exact isMaximalAbelianInP_iff_isMaximalAbelianIn.mpr <| .mk bot_le (by simp)
    fun _ h𝔟 _ _ ↦ h ▸ h𝔟

variable (θ) in
/-- Every abelian subspace of $`\mathfrak{p}` lies in a maximal one, by Zorn's lemma. -/
theorem exists_isMaximalAbelianInP_ge {𝔟 : Submodule R L} (h𝔟 : 𝔟 ≤ θ.cartanP)
    (hab : ∀ x ∈ 𝔟, ∀ y ∈ 𝔟, ⁅x, y⁆ = 0) : ∃ 𝔞, 𝔟 ≤ 𝔞 ∧ θ.IsMaximalAbelianInP 𝔞 :=
  (exists_isMaximalAbelianIn_ge h𝔟 hab).imp
    fun _ h ↦ ⟨h.1, isMaximalAbelianInP_iff_isMaximalAbelianIn.mpr h.2⟩

/-- Every element of $`\mathfrak{p}` lies in a maximal abelian subspace of $`\mathfrak{p}`. -/
theorem exists_isMaximalAbelianInP_mem (hx : x ∈ θ.cartanP) :
    ∃ 𝔞, θ.IsMaximalAbelianInP 𝔞 ∧ x ∈ 𝔞 := by
  obtain ⟨𝔞, hx𝔞, h𝔞⟩ := exists_isMaximalAbelianInP_ge θ
    ((span_singleton_le_iff_mem _ _).mpr hx) fun a ha b hb ↦ by
      obtain ⟨r, rfl⟩ := mem_span_singleton.mp ha
      obtain ⟨s, rfl⟩ := mem_span_singleton.mp hb
      simp
  exact ⟨𝔞, h𝔞, hx𝔞 (mem_span_singleton_self x)⟩

/-- $`\mathfrak{p}` has a maximal abelian subspace. -/
theorem exists_isMaximalAbelianInP (θ : L ≃ₗ⁅R⁆ L) : ∃ 𝔞, θ.IsMaximalAbelianInP 𝔞 :=
  (exists_isMaximalAbelianInP_mem (zero_mem θ.cartanP)).imp fun _ h ↦ h.1

end LieEquiv
