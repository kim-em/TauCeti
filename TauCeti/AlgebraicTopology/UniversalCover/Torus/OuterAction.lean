/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.FundamentalGroup.OuterAction
public import TauCeti.AlgebraicTopology.FundamentalGroup.TopologicalMonoid
public import TauCeti.AlgebraicTopology.UniversalCover.Torus.FundamentalGroup
public import TauCeti.NumberTheory.Modular.Relations
public import TauCeti.Topology.Circle.MatrixAction
import scripts.DocRoles

set_option doc.verso true

/-!
# Linear homeomorphisms of the torus acting on its fundamental group

Identify $`\pi_1(S^1 \times S^1, (1, 1))` with $`\mathbb{Z} \times \mathbb{Z}` by the degrees of the
two coordinate loops ({name}`TauCeti.torusFundamentalGroupMulEquiv`, from
{module}`TauCeti.AlgebraicTopology.UniversalCover.Torus.FundamentalGroup`). The homeomorphism
{forward_lean}`Matrix.GeneralLinearGroup.torusHomeomorph A`,
$`(a, b) \mapsto (a^A_{00} b^A_{01}, a^A_{10} b^A_{11})`, of an invertible integral matrix $`A` then
acts on $`\pi_1` by $`A` on column vectors, for any path from the base point to its image
({forward}`TauCeti.torusFundamentalGroupMulEquiv_homeomorphMulAutOfPath`): the degree of a loop
$`t \mapsto x(t)^a \cdot y(t)^b` is $`a \operatorname{deg} x + b \operatorname{deg} y`
({name}`Circle.degree_eq_of_forall_eq_zpow_mul_zpow`), and conjugating a loop by a path does not
change its degree.

Since $`\pi_1(S^1 \times S^1)` is commutative ({name}`FundamentalGroup.instCommGroup`, as
$`S^1 \times S^1` is a topological monoid), its outer automorphisms are its automorphisms, so
distinct matrices give distinct outer actions
({forward}`TauCeti.homeomorphOuterAction_torusHomeomorph_injective`). For the shear
$`(u, v) \mapsto (u, u + v)`, of matrix $`T' = [[1, 0], [1, 1]]`
({name}`TauCeti.ModularGroup.tPrime`), the generator $`(1, 0)` goes to $`(1, 1)` and $`(0, 1)` is
fixed; its transpose, the shear $`(u, v) \mapsto (u + v, v)` of matrix $`T = [[1, 1], [0, 1]]`
({name}`ModularGroup.T`), has a different outer action
({forward}`TauCeti.homeomorphOuterAction_torusHomeomorph_shear_ne`).

## Main results

* {forward}`TauCeti.torusFundamentalGroupMulEquiv_homeomorphMulAutOfPath`: $`A` acts on $`\pi_1` by
  $`A`.
* {forward}`TauCeti.homeomorphOuterAction_torusHomeomorph_injective`: $`A \mapsto \Psi(A)` is
  injective on $`\operatorname{GL}_2(\mathbb{Z})`.
* {forward}`TauCeti.torusFundamentalGroupMulEquiv_homeomorphMulAutOfPath_shear` and
  {forward}`TauCeti.homeomorphOuterAction_torusHomeomorph_shear_ne`: the shear
  $`(u, v) \mapsto (u, u + v)` acts on $`\pi_1` by $`(1, 0) \mapsto (1, 1)`,
  $`(0, 1) \mapsto (0, 1)`, and its outer action differs from that of its transpose.
-/

public section

noncomputable section

open TauCeti FundamentalGroup Multiplicative Matrix.SpecialLinearGroup

namespace TauCeti

/-- *A linear homeomorphism of the torus acts on $`\pi_1` by its matrix.* For
$`A \in \operatorname{GL}_2(\mathbb{Z})` and any path {lean}`δ` from $`(1, 1)` to its image, the
automorphism of $`\pi_1(S^1 \times S^1, (1, 1)) \cong \mathbb{Z} \times \mathbb{Z}` induced by
{lean}`Matrix.GeneralLinearGroup.torusHomeomorph A` sends $`(p, q)` to $`A(p, q)`. -/
theorem torusFundamentalGroupMulEquiv_homeomorphMulAutOfPath (A : GL (Fin 2) ℤ)
    (δ : Path ((1 : Circle), (1 : Circle)) (A.torusHomeomorph (1, 1)))
    (g : FundamentalGroup (Circle × Circle) (1, 1)) :
    torusFundamentalGroupMulEquiv (1, 1) (A.torusHomeomorph.homeomorphMulAutOfPath δ g) =
      (ofAdd (A 0 0 * toAdd (torusFundamentalGroupMulEquiv (1, 1) g).1 +
          A 0 1 * toAdd (torusFundamentalGroupMulEquiv (1, 1) g).2),
        ofAdd (A 1 0 * toAdd (torusFundamentalGroupMulEquiv (1, 1) g).1 +
          A 1 1 * toAdd (torusFundamentalGroupMulEquiv (1, 1) g).2)) := by
  obtain ⟨γ, rfl⟩ : ∃ γ : Path ((1 : Circle), (1 : Circle)) (1, 1),
      fromPath (Path.Homotopic.Quotient.mk γ) = g := ⟨_, fromPath_mk_out g⟩
  rw [Homeomorph.homeomorphMulAutOfPath_fromPath, torusFundamentalGroupMulEquiv_fromPath,
    torusFundamentalGroupMulEquiv_fromPath]
  simp only [toAdd_ofAdd, Path.map_trans]
  -- conjugating by the coordinates of `δ` does not change the degrees
  have h₁ := Circle.degree_symm_trans_trans
    ((γ.map A.torusHomeomorph.continuous).map continuous_fst) (δ.map continuous_fst).symm
  have h₂ := Circle.degree_symm_trans_trans
    ((γ.map A.torusHomeomorph.continuous).map continuous_snd) (δ.map continuous_snd).symm
  rw [Path.symm_symm, Path.map_symm] at h₁ h₂
  rw [h₁, h₂, Circle.degree_eq_of_forall_eq_zpow_mul_zpow γ
      ((γ.map A.torusHomeomorph.continuous).map continuous_fst) (A 0 0) (A 0 1) fun t ↦ by simp,
    Circle.degree_eq_of_forall_eq_zpow_mul_zpow γ
      ((γ.map A.torusHomeomorph.continuous).map continuous_snd) (A 1 0) (A 1 1) fun t ↦ by simp]

/-- *Distinct matrices act by distinct outer automorphisms.* The outer action of
{forward_lean}`Matrix.GeneralLinearGroup.torusHomeomorph A` on $`\pi_1(S^1 \times S^1, (1, 1))`
determines $`A`. -/
theorem homeomorphOuterAction_torusHomeomorph_injective :
    Function.Injective fun A : GL (Fin 2) ℤ ↦
      homeomorphOuterAction ((1 : Circle), (1 : Circle)) A.torusHomeomorph := by
  intro A B hAB
  let δ := PathConnectedSpace.somePath ((1 : Circle), (1 : Circle)) (A.torusHomeomorph (1, 1))
  let ε := PathConnectedSpace.somePath ((1 : Circle), (1 : Circle)) (B.torusHomeomorph (1, 1))
  -- the fundamental group is commutative (Eckmann–Hilton), so outer automorphisms are
  -- automorphisms; the instance is stated at `1 : Circle × Circle`, which is `(1, 1)` by
  -- definition of the product `One`, so `inferInstanceAs` transfers it
  have : IsMulCommutative (FundamentalGroup (Circle × Circle) (1, 1)) :=
    inferInstanceAs (IsMulCommutative (FundamentalGroup (Circle × Circle) 1))
  have h : A.torusHomeomorph.homeomorphMulAutOfPath δ =
      B.torusHomeomorph.homeomorphMulAutOfPath ε := by
    have := congrArg OuterAut.mulEquivOfIsMulCommutative hAB
    simp only [Homeomorph.homeomorphOuterAction_apply _ δ,
      Homeomorph.homeomorphOuterAction_apply _ ε] at this
    rwa [QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, OuterAut.mulEquivOfIsMulCommutative_mk,
      OuterAut.mulEquivOfIsMulCommutative_mk] at this
  -- evaluate on the two generators `(1, 0)` and `(0, 1)` to read off the columns
  have hcol (p q : ℤ) := congrArg (torusFundamentalGroupMulEquiv (1, 1))
    (DFunLike.congr_fun h ((torusFundamentalGroupMulEquiv (1, 1)).symm (ofAdd p, ofAdd q)))
  simp only [torusFundamentalGroupMulEquiv_homeomorphMulAutOfPath, MulEquiv.apply_symm_apply,
    toAdd_ofAdd, Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq] at hcol
  have h₁ := hcol 1 0
  have h₂ := hcol 0 1
  simp only [mul_one, mul_zero, add_zero, zero_add] at h₁ h₂
  refine Units.ext (Matrix.ext fun i j ↦ ?_)
  fin_cases i <;> fin_cases j
  exacts [h₁.1, h₂.1, h₁.2, h₂.2]

/-- The shear $`(u, v) \mapsto (u, u + v)` is $`(a, b) \mapsto (a, a b)` on $`S^1 \times S^1`. -/
theorem torusHomeomorph_toGL_tPrime_apply (q : Circle × Circle) :
    (toGL ModularGroup.tPrime).torusHomeomorph q = (q.1, q.1 * q.2) := by
  simp

/-- The shear $`(u, v) \mapsto (u + v, v)` is $`(a, b) \mapsto (a b, b)` on $`S^1 \times S^1`. -/
theorem torusHomeomorph_toGL_T_apply (q : Circle × Circle) :
    (toGL ModularGroup.T).torusHomeomorph q = (q.1 * q.2, q.2) := by
  simp [ModularGroup.coe_T]

/-- *The shear $`(u, v) \mapsto (u, u + v)` on $`\pi_1`.* It sends the generator $`(1, 0)` of
$`\pi_1(S^1 \times S^1) \cong \mathbb{Z}^2` to $`(1, 1)` and fixes $`(0, 1)`. -/
theorem torusFundamentalGroupMulEquiv_homeomorphMulAutOfPath_shear
    (δ : Path ((1 : Circle), (1 : Circle)) ((toGL ModularGroup.tPrime).torusHomeomorph (1, 1))) :
    torusFundamentalGroupMulEquiv (1, 1)
        ((toGL ModularGroup.tPrime).torusHomeomorph.homeomorphMulAutOfPath δ
          ((torusFundamentalGroupMulEquiv (1, 1)).symm (ofAdd 1, ofAdd 0))) = (ofAdd 1, ofAdd 1) ∧
      torusFundamentalGroupMulEquiv (1, 1)
        ((toGL ModularGroup.tPrime).torusHomeomorph.homeomorphMulAutOfPath δ
          ((torusFundamentalGroupMulEquiv (1, 1)).symm (ofAdd 0, ofAdd 1))) =
        (ofAdd 0, ofAdd 1) := by
  refine ⟨?_, ?_⟩ <;> rw [torusFundamentalGroupMulEquiv_homeomorphMulAutOfPath] <;>
    simp

/-- *The two shears have different outer actions*: the images of $`(u, v) \mapsto (u, u + v)` and of
its transpose $`(u, v) \mapsto (u + v, v)` in $`\operatorname{Out}(\pi_1(S^1 \times S^1))` differ.
-/
theorem homeomorphOuterAction_torusHomeomorph_shear_ne :
    homeomorphOuterAction ((1 : Circle), (1 : Circle)) (toGL ModularGroup.tPrime).torusHomeomorph ≠
      homeomorphOuterAction ((1 : Circle), (1 : Circle)) (toGL ModularGroup.T).torusHomeomorph :=
  fun h ↦ by
    have := congrArg (fun A : GL (Fin 2) ℤ ↦ (A : Matrix (Fin 2) (Fin 2) ℤ) 0 1)
      (homeomorphOuterAction_torusHomeomorph_injective h)
    simp [ModularGroup.coe_T] at this

end TauCeti
