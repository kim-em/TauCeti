/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.SurfaceGroup.Basic
public import TauCeti.RepresentationTheory.Homological.GroupCohomology.Finrank
public import TauCeti.RepresentationTheory.Homological.GroupCohomology.PresentedGroup
public import TauCeti.RepresentationTheory.InvariantForm
import TauCeti.RepresentationTheory.Coinvariants
import TauCeti.RepresentationTheory.Dual
import scripts.DocRoles

set_option doc.verso true

/-!
# One-cocycles and first cohomology of closed surface groups

Let $`\pi = S^+(g, 0) = \langle a_1, b_1, \ldots, a_g, b_g | [a_1, b_1] \cdots [a_g, b_g]\rangle` be
the fundamental group of the closed orientable surface of genus $`g`
({forward_lean}`TauCeti.SurfaceGroup.Orientable g 0`), and let $`\rho` be a representation of $`\pi`
on a finite-dimensional vector space $`V` over a field $`k`. This file computes the dimensions of
the one-cocycles $`Z^1(\pi, V)` and of the first cohomology $`H^1(\pi, V)`:

$`\dim Z^1(\pi, V) + \dim V = 2g \dim V + \dim V_{\pi}`,
$`\dim H^1(\pi, V) + 2 \dim V = 2g \dim V + \dim V^{\pi} + \dim V_{\pi}`,

where $`V^{\pi}` are the invariants and $`V_{\pi} = V / \langle\rho h v - v\rangle` the coinvariants
({forward}`Representation.finrank_cocycles₁_orientable_add_finrank`,
{forward}`Representation.finrank_H1_orientable_add_two_mul_finrank`). When $`V` carries a
nondegenerate $`\pi`-invariant bilinear form, $`V` is self-dual and $`\dim V_{\pi} = \dim V^{\pi}`,
so

$`\dim Z^1(\pi, V) = (2g - 1) \dim V + \dim V^{\pi}`,
$`\dim H^1(\pi, V) = (2g - 2) \dim V + 2 \dim V^{\pi}`

({forward}`Representation.finrank_cocycles₁_orientable_add_finrank_of_isInvariantForm`,
{forward}`Representation.finrank_H1_orientable_add_two_mul_finrank_of_isInvariantForm`). For the
adjoint representation $`k_{\operatorname{Ad}} \rho` of a homomorphism $`\rho : \pi \to K` into a
compact Lie group with an $`\operatorname{Ad}`-invariant inner product,
$`Z^1(\pi, k_{\operatorname{Ad}} \rho)` is the Zariski tangent space of the representation variety
$`\operatorname{Hom}(\pi, K)` at $`\rho` and $`V^{\pi}` is the Lie algebra of the centralizer of
$`\rho`, so these are the group-cohomological form of the dimension $`(2g - 1) \dim k + \dim H^0` of
the framed moduli of flat connections and of the Euler formula
$`\dim H^1 = (2g - 2) \dim k + 2 \dim H^0` for their deformation complex.

## The Fox computation

By {name}`Representation.presentedCocyclesEquiv`, a one-cocycle is its tuple $`v` of values at the
$`2g` generators, subject to the vanishing of the Fox map of the relator $`r`, the value $`c_v(r)`
of the free cocycle. So $`\dim Z^1 = 2g \dim V - \dim(\text{range of the Fox map})`, and the point
is that the range of the Fox map is exactly the coinvariant kernel $`\langle\rho h y - y\rangle`
({forward}`Representation.range_foxMap_orientableRelator`).

* The relator is a product of commutators, so its Fox map lands in the coinvariant kernel
  ({name}`Representation.range_foxMap_le_coinvariantsKer`).
* Conversely, let $`\psi` be a functional killing the range. Writing $`u_i` for the product of the
  first $`i` commutators $`[a_j, b_j] = a_j^{-1} b_j^{-1} a_j b_j`, the free cocycle with value $`y`
  at $`a_i` and zero at the other generators takes the value
  $`\rho(u_i)((\rho(a_i^{-1} b_i^{-1}) - \rho(a_i^{-1}))(y))` at $`r`, and the one with value $`y`
  at $`b_i` takes $`\rho(u_i)((\rho(a_i^{-1} b_i^{-1} a_i) - \rho(a_i^{-1} b_i^{-1}))(y))`. By
  induction on $`i`, these two equations force $`\psi \circ \rho u_i = \psi` and then
  $`\psi \circ \rho a_i = \psi \circ \rho b_i = \psi`, so $`\psi` is invariant; by duality the range
  is the whole coinvariant kernel.

## References

* W. M. Goldman, _The symplectic nature of fundamental groups of surfaces_, Advances in Mathematics
  54 (1984), 200–225, §1 (the Zariski tangent space
  $`Z^1(\pi; \mathfrak{g}_{\operatorname{Ad}} \rho)` and its dimension).
* R. H. Fox, _Free differential calculus. I. Derivation in the free group ring_, Annals of
  Mathematics 57 (1953), 547–560.
-/

public section

open CategoryTheory Module groupCohomology TauCeti TauCeti.SurfaceGroup
open scoped commutatorElement

namespace Representation

variable {k : Type} [Field k] {g : ℕ}

section Fox

variable {V : Type*} [AddCommGroup V] [Module k V] (ρ : Representation k (Orientable g 0) V)

/-- *The Fox derivative of a handle.* The value at the {lean}`i`-th handle commutator
$`a_i^{-1} b_i^{-1} a_i b_i` of the free cocycle with values {lean}`v` at the generators, given by
Fox's formula
$`(\rho(a_i^{-1} b_i^{-1}) - \rho(a_i^{-1}))(v(a_i)) + (\rho(a_i^{-1} b_i^{-1} a_i) - \rho(a_i^{-1} b_i^{-1}))(v(b_i))`.
-/
theorem freeCocycle_orientableHandle (i : Fin g) (v : OrientableGenerator g 0 → V) :
    freeCocycle (ρ.comp (PresentedGroup.mk _)) v (orientableHandle g 0 i) =
      ρ (Orientable.a g 0 i)⁻¹ (ρ (Orientable.b g 0 i)⁻¹ (v (.a i))) -
        ρ (Orientable.a g 0 i)⁻¹ (v (.a i)) +
      (ρ (Orientable.a g 0 i)⁻¹ (ρ (Orientable.b g 0 i)⁻¹ (ρ (Orientable.a g 0 i) (v (.b i)))) -
        ρ (Orientable.a g 0 i)⁻¹ (ρ (Orientable.b g 0 i)⁻¹ (v (.b i)))) := by
  rw [orientableHandle_def g 0, ← coe_freeCocycleEquiv_symm_apply,
    cocycles₁_apply_inv_mul_inv_mul_mul]
  simp [Orientable.a_def, Orientable.b_def, PresentedGroup.of, mul_apply_eq_comp]

/-- The Fox map of the surface relator at a tuple supported on the generators of the {lean}`i`-th
handle: the value of the free cocycle at the {lean}`i`-th commutator, moved by the product of the
earlier commutators. -/
private theorem foxMap_orientableRelator_eq (i : Fin g) (v : OrientableGenerator g 0 → V)
    (hv : ∀ j ≠ i, v (.a j) = 0 ∧ v (.b j) = 0) :
    foxMap (ρ.comp (PresentedGroup.mk _)) (orientableRelator g 0) v =
      ρ (PresentedGroup.mk _ ((List.ofFn (orientableHandle g 0)).take i).prod)
        (freeCocycle (ρ.comp (PresentedGroup.mk _)) v (orientableHandle g 0 i)) := by
  -- The Fox maps of the other handles vanish at `v`, so only the `i`-th summand of the product
  -- rule survives.
  have hK (j : Fin g) (hj : j ≠ i) :
      foxMap (ρ.comp (PresentedGroup.mk _)) (orientableHandle g 0 j) v = 0 := by
    rw [foxMap_apply, freeCocycle_orientableHandle]
    simp [(hv j hj).1, (hv j hj).2]
  rw [congrArg (fun w ↦ foxMap _ w v) (orientableRelator_zero_eq_prod g), foxMap_prod_ofFn,
    Finset.sum_eq_single i (fun j _ hj ↦ by rw [hK j hj, map_zero]) (by simp), foxMap_apply,
    MonoidHom.comp_apply]

/-- A functional invariant under {lean}`c` is invariant under $`c^{-1}`. -/
private theorem apply_inv_eq {ψ : Module.Dual k V} {c : Orientable g 0}
    (hc : ∀ y, ψ (ρ c y) = ψ y) (y : V) : ψ (ρ c⁻¹ y) = ψ y := by
  rw [← hc, self_inv_apply]

/-- The two equations which the Fox map of one handle imposes on a functional {lean}`ψ` force
{lean}`ψ` to be invariant under both generators {lean}`a` and {lean}`b` of the handle. -/
private theorem apply_eq_of_handle {ψ : Module.Dual k V} {a b : Orientable g 0}
    (h₁ : ∀ y, ψ (ρ a⁻¹ (ρ b⁻¹ y)) = ψ (ρ a⁻¹ y))
    (h₂ : ∀ y, ψ (ρ a⁻¹ (ρ b⁻¹ (ρ a y))) = ψ (ρ a⁻¹ (ρ b⁻¹ y))) :
    (∀ y, ψ (ρ a y) = ψ y) ∧ ∀ y, ψ (ρ b y) = ψ y := by
  have ha' (y : V) : ψ (ρ a⁻¹ y) = ψ y := by
    rw [← h₁, ← h₂, h₁, inv_self_apply]
  have hb' (y : V) : ψ (ρ b⁻¹ y) = ψ y := by
    rw [← ha' (ρ b⁻¹ y), h₁, ha']
  exact ⟨fun y ↦ by rw [← ha' (ρ a y), inv_self_apply],
    fun y ↦ by rw [← hb' (ρ b y), inv_self_apply]⟩

/-- Induction along the handles: a functional killing the range of the Fox map of the surface
relator is invariant under the product $`u_n` of the first {lean}`n` commutators and under the
generators of the first {lean}`n` handles. -/
private theorem apply_eq_of_forall_foxMap_take (ψ : Module.Dual k V)
    (hψ : ∀ v, ψ (foxMap (ρ.comp (PresentedGroup.mk _)) (orientableRelator g 0) v) = 0) (n : ℕ)
    (hn : n ≤ g) :
    (∀ y, ψ (ρ (PresentedGroup.mk _ ((List.ofFn (orientableHandle g 0)).take n).prod) y) = ψ y) ∧
      ∀ j : Fin g, (j : ℕ) < n →
        (∀ y, ψ (ρ (Orientable.a g 0 j) y) = ψ y) ∧ ∀ y, ψ (ρ (Orientable.b g 0 j) y) = ψ y := by
  induction n with
  | zero => exact ⟨fun y ↦ by simp, fun j hj ↦ absurd hj (Nat.not_lt_zero _)⟩
  | succ n ih =>
    obtain ⟨hP, hgen⟩ := ih (by omega)
    set i : Fin g := ⟨n, by omega⟩
    have hsupp (x : OrientableGenerator g 0) (y : V) (hx : x = .a i ∨ x = .b i) :
        ∀ j ≠ i, (Pi.single x y : OrientableGenerator g 0 → V) (.a j) = 0 ∧
          (Pi.single x y : OrientableGenerator g 0 → V) (.b j) = 0 := by
      intro j hj
      rcases hx with rfl | rfl <;> simp [hj]
    -- The two equations imposed by the generators of the `n`-th handle.
    obtain ⟨ha, hb⟩ := apply_eq_of_handle ρ (ψ := ψ) (a := Orientable.a g 0 i)
      (b := Orientable.b g 0 i) (fun y ↦ by
        have := hψ (Pi.single (.a i) y)
        rw [foxMap_orientableRelator_eq ρ i _ (hsupp _ y (.inl rfl)), hP,
          freeCocycle_orientableHandle] at this
        simpa [sub_eq_zero] using this) (fun y ↦ by
        have := hψ (Pi.single (.b i) y)
        rw [foxMap_orientableRelator_eq ρ i _ (hsupp _ y (.inr rfl)), hP,
          freeCocycle_orientableHandle] at this
        simpa [sub_eq_zero] using this)
    refine ⟨fun y ↦ ?_, fun j hj ↦ ?_⟩
    · rw [List.prod_take_succ _ _ (by simp; omega), List.getElem_ofFn, map_mul, map_mul,
        mul_apply_eq_comp, hP, Orientable.mk_orientableHandle g 0 i]
      simp only [map_mul, mul_apply_eq_comp, hb, ha, apply_inv_eq ρ hb, apply_inv_eq ρ ha]
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | hj
      · exact hgen j hj
      · obtain rfl : j = i := Fin.ext hj
        exact ⟨ha, hb⟩

/-- *A functional killing the range of the Fox map of the surface relator is invariant.* -/
private theorem apply_eq_of_forall_foxMap_orientableRelator (ψ : Module.Dual k V)
    (hψ : ∀ v, ψ (foxMap (ρ.comp (PresentedGroup.mk _)) (orientableRelator g 0) v) = 0)
    (h : Orientable g 0) (y : V) :
    ψ (ρ h y) = ψ y := by
  have hgen := (apply_eq_of_forall_foxMap_take ρ ψ hψ g le_rfl).2
  induction (PresentedGroup.closure_range_of _).ge (Subgroup.mem_top h)
    using Subgroup.closure_induction generalizing y with
  | mem _ hx =>
    obtain ⟨x, rfl⟩ := hx
    rcases x with j | j | j
    · exact Orientable.a_def g 0 j ▸ (hgen j j.isLt).1 y
    · exact Orientable.b_def g 0 j ▸ (hgen j j.isLt).2 y
    · exact j.elim0
  | one => simp
  | mul a b _ _ ha hb => rw [map_mul, mul_apply_eq_comp, ha, hb]
  | inv a _ ha => exact apply_inv_eq ρ ha y

/-- *The range of the Fox map of the surface relator is the coinvariant kernel.* The Fox map
$`v \mapsto c_v(r)` of the relator $`r = [a_1, b_1] \cdots [a_g, b_g]` of $`S^+(g, 0)` has range the
span of the $`\rho h y - y`. -/
theorem range_foxMap_orientableRelator :
    LinearMap.range (foxMap (ρ.comp (PresentedGroup.mk _)) (orientableRelator g 0)) =
      Coinvariants.ker ρ := by
  refine le_antisymm ?_ ?_
  · rw [← coinvariantsKer_comp_of_surjective _ _ (PresentedGroup.mk_surjective _)]
    exact range_foxMap_le_coinvariantsKer _ (orientableRelator_mem_commutator g)
  · rw [← Subspace.dualAnnihilator_le_dualAnnihilator_iff, dualAnnihilator_coinvariantsKer]
    intro ψ hψ
    rw [Submodule.mem_dualAnnihilator] at hψ
    exact TauCeti.Representation.mem_invariants_dual_iff.2 fun h y ↦
      apply_eq_of_forall_foxMap_orientableRelator ρ ψ (fun v ↦ hψ _ ⟨v, rfl⟩) h y

variable [FiniteDimensional k V]

/-- *The dimension of the one-cocycles of a closed surface group.* For a representation of
$`S^+(g, 0)` on a finite-dimensional space {lean}`V`,
$`\dim Z^1(S^+(g, 0), V) + \dim V = 2g \dim V + \dim V_{\pi}`, where $`V_{\pi}` is the space of
coinvariants. -/
theorem finrank_cocycles₁_orientable_add_finrank :
    finrank k (cocycles₁ (Rep.of ρ)) + finrank k V =
      2 * g * finrank k V + finrank k ρ.Coinvariants := by
  have hZ : finrank k (cocycles₁ (Rep.of ρ)) = finrank k
      (LinearMap.ker (foxMap (ρ.comp (PresentedGroup.mk _)) (orientableRelator g 0))) := by
    rw [(presentedCocyclesEquiv ρ).finrank_eq, iInf_singleton]
  have hrn := LinearMap.finrank_range_add_finrank_ker
    (foxMap (ρ.comp (PresentedGroup.mk _)) (orientableRelator g 0))
  -- `ρ.Coinvariants` is by definition the quotient `V ⧸ Coinvariants.ker ρ`.
  have hq : finrank k ρ.Coinvariants + finrank k (Coinvariants.ker ρ) = finrank k V :=
    Submodule.finrank_quotient_add_finrank (Coinvariants.ker ρ)
  rw [range_foxMap_orientableRelator, Module.finrank_pi_fintype] at hrn
  simp only [Finset.sum_const, Finset.card_univ, card_orientableGenerator, add_zero,
    smul_eq_mul] at hrn
  omega

end Fox

section Cohomology

variable {V : Type} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
  (ρ : Representation k (Orientable g 0) V)

/-- *The dimension of the first cohomology of a closed surface group.* For a representation of
$`S^+(g, 0)` on a finite-dimensional space {lean}`V`,
$`\dim H^1(S^+(g, 0), V) + 2 \dim V = 2g \dim V + \dim V^{\pi} + \dim V_{\pi}`, where $`V^{\pi}` and
$`V_{\pi}` are the invariants and the coinvariants. -/
theorem finrank_H1_orientable_add_two_mul_finrank :
    finrank k (H1 (Rep.of ρ)) + 2 * finrank k V =
      2 * g * finrank k V + finrank k ρ.invariants + finrank k ρ.Coinvariants := by
  have h₁ := finrank_cocycles₁_orientable_add_finrank ρ
  -- `Rep.of ρ` has carrier `V` and representation `ρ` by definition.
  have h₂ : finrank k (coboundaries₁ (Rep.of ρ)) + finrank k ρ.invariants = finrank k V :=
    finrank_coboundaries₁_add_finrank_invariants (Rep.of ρ)
  have h₃ := finrank_H1_add_finrank_coboundaries₁ (Rep.of ρ)
  omega

variable {B : LinearMap.BilinForm k V}

/-- *The dimension of the one-cocycles of a closed surface group, for a self-dual
representation.* If {lean}`V` carries a nondegenerate {name}`π`-invariant bilinear form, then
$`\dim Z^1(S^+(g, 0), V) + \dim V = 2g \dim V + \dim V^{\pi}`, that is
$`\dim Z^1 = (2g - 1) \dim V + \dim V^{\pi}`. -/
theorem finrank_cocycles₁_orientable_add_finrank_of_isInvariantForm
    (hB : TauCeti.Representation.IsInvariantForm ρ B) (hB' : B.Nondegenerate) :
    finrank k (cocycles₁ (Rep.of ρ)) + finrank k V =
      2 * g * finrank k V + finrank k ρ.invariants := by
  rw [finrank_cocycles₁_orientable_add_finrank,
    finrank_coinvariants_eq_finrank_invariants_dual,
    (hB.equivDual hB').invariantsLinearEquiv.finrank_eq]

/-- *The Euler formula for the first cohomology of a closed surface group.* If {lean}`V` carries a
nondegenerate {name}`π`-invariant bilinear form, then
$`\dim H^1(S^+(g, 0), V) + 2 \dim V = 2g \dim V + 2 \dim V^{\pi}`, that is
$`\dim H^1 = (2g - 2) \dim V + 2 \dim V^{\pi}`. -/
theorem finrank_H1_orientable_add_two_mul_finrank_of_isInvariantForm
    (hB : TauCeti.Representation.IsInvariantForm ρ B) (hB' : B.Nondegenerate) :
    finrank k (H1 (Rep.of ρ)) + 2 * finrank k V =
      2 * g * finrank k V + 2 * finrank k ρ.invariants := by
  rw [finrank_H1_orientable_add_two_mul_finrank,
    finrank_coinvariants_eq_finrank_invariants_dual,
    (hB.equivDual hB').invariantsLinearEquiv.finrank_eq]
  ring

end Cohomology

end Representation
