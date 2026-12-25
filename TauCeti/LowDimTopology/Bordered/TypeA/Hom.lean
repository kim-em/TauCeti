/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.AInfinity.Module.Right.Hom.Ungraded
public import TauCeti.LowDimTopology.Bordered.TypeA.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Maps induced on box tensor products by morphisms of $`A_\infty` modules

A morphism $`f` of $`A_\infty` right modules from $`M` to $`M'`
({name}`TauCeti.UngradedAInfinityRightModuleHom`) induces the map
$`T_f (m \otimes x) = \sum_k (f_{k+1} \otimes 1) (m \otimes \delta^k (x))` on the box tensor
products of {module}`TauCeti.LowDimTopology.Bordered.TypeA.Basic`
({forward}`TauCeti.TypeDStructure.typeABoxMapOfHom`). It is the off-diagonal component of the box
tensor differential of the mapping cone of $`f`
({name}`TauCeti.UngradedAInfinityRightModuleHom.cone`), which is block triangular with diagonal
blocks the box tensor differentials of $`M` and $`M'`; since that differential squares to zero,
$`\partial' \circ T_f = T_f \circ \partial` under either boundedness hypothesis (a bounded type $`D`
structure, or bounded modules and morphism). For a bounded type $`D` structure or a bounded module,
the identity morphism induces the identity. For any type $`D` structure, an $`A`-linear chain map
$`g` of differential modules induces $`\varphi \mapsto g \circ \varphi`.

## Main definitions

* {forward}`TauCeti.TypeDStructure.typeABoxMapOfHom`: the map of box tensor products induced by a
  morphism of $`A_\infty` modules.

## Main results

* {forward}`TauCeti.TypeDStructure.typeABoxDifferential_typeABoxMapOfHom_of_isBounded`,
  {forward}`TauCeti.TypeDStructure.typeABoxDifferential_typeABoxMapOfHom_of_lt` and
  {forward}`TauCeti.TypeDStructure.typeABoxDifferential_typeABoxMapOfHom_of_act_eq_zero`: morphisms
  of $`A_\infty` modules induce chain maps, $`\partial' \circ T_f = T_f \circ \partial`, when the
  type $`D` structure, respectively the modules and the morphism, are bounded.
* {forward}`TauCeti.TypeDStructure.typeABoxMapOfHom_apply_eq_sum`: the induced map as a finite sum
  over paths of generators.
* {forward}`TauCeti.TypeDStructure.typeABoxMapOfHom_id_of_isBounded`,
  {forward}`TauCeti.TypeDStructure.typeABoxMapOfHom_id_of_act_eq_zero` and
  {forward}`TauCeti.TypeDStructure.typeABoxMapOfHom_toUngradedAInfinityRightModuleHom`: for a
  bounded type $`D` structure or a bounded module, the identity induces the identity; for any type
  $`D` structure, a chain map $`g` of differential modules induces
  $`\varphi \mapsto g \circ \varphi`.

## References

* R. Lipshitz, P. S. Ozsváth and D. P. Thurston, _Bordered Heegaard Floer homology_, Mem. Amer.
  Math. Soc. *254* (2018), no. 1216, [arXiv:0810.0687](https://arxiv.org/abs/0810.0687),
  Chapter 2 (morphisms of $`A_\infty` modules and the maps they induce on box tensor products).
-/

public section

open Finset MulOpposite

namespace TauCeti

namespace TypeDStructure

variable {R A M M' : Type*} [CommRing R] [Ring A] [Algebra R A] [AddCommGroup M] [Module R M]
  [AddCommGroup M'] [Module R M'] {d : A →ₗ[R] A} {S : Type*} {ι : S → A} {X : Type*} [Fintype X]
  [DecidableEq X] {Mm : UngradedAInfinityRightModule d M} {Mm' : UngradedAInfinityRightModule d M'}

/-- The *map induced on box tensor products* by a morphism {lean}`f` of $`A_\infty` modules from
{lean}`M` to {lean}`M'`: on row vectors,
$`\varphi \mapsto \sum_k (f_{k+1} \otimes 1) (\varphi \otimes \delta^k)`, the sum over the paths of
generators $`x_0 \to \cdots \to x_n = z` of
$`f_{n+1}(\varphi x_0, \delta x_0 x_1, \ldots, \delta x_{n-1} x_n)`
({forward}`TauCeti.TypeDStructure.typeABoxMapOfHom_apply_eq_sum`). It is the {lean}`M'`-component of
the box tensor differential of the mapping cone of {lean}`f`, restricted to row vectors with values
in {lean}`M`. As for {name}`TauCeti.TypeDStructure.typeABoxDifferential`, the sum is finite when
{lean}`N`, or {lean}`M`, {lean}`M'` and {lean}`f`, are bounded; the construction is $`0` by
convention whenever the operations of the matrix module of the mapping cone of {lean}`f` along the
coefficient matrix $`\delta` of {lean}`N` do not vanish from some arity on. -/
noncomputable def typeABoxMapOfHom (N : TypeDStructure d ι X)
    (f : UngradedAInfinityRightModuleHom Mm Mm') : (X → M) →ₗ[R] X → M' :=
  (LinearMap.snd R M M').compLeft X ∘ₗ N.typeABoxDifferential f.cone ∘ₗ
    (LinearMap.inl R M M').compLeft X

theorem typeABoxMapOfHom_apply (N : TypeDStructure d ι X)
    (f : UngradedAInfinityRightModuleHom Mm Mm') (φ : X → M) (z : X) :
    N.typeABoxMapOfHom f φ z = (N.typeABoxDifferential f.cone (fun x => (φ x, 0)) z).2 :=
  (rfl)

/-- *The induced map as a sum over paths.* When the operations
$`m_{n+1}(\cdot, \delta, \ldots, \delta)` of the matrix module of the mapping cone of {lean}`f`
vanish for $`n \ge K`, the {lean}`z`-component of $`T_f \varphi` is the sum, over the paths
$`x_0 \to \cdots \to x_n = z` of length $`n < K`, of
$`f_{n+1}(\varphi x_0, \delta x_0 x_1, \ldots)`. -/
theorem typeABoxMapOfHom_apply_eq_sum (N : TypeDStructure d ι X)
    (f : UngradedAInfinityRightModuleHom Mm Mm') {K : ℕ}
    (hK : ∀ n, K ≤ n → (f.cone.matrixAct X n fun _ => N.coeff) = 0) (φ : X → M) (z : X) :
    N.typeABoxMapOfHom f φ z = ∑ n ∈ range K, ∑ x : Fin (n + 1) → X,
      if x (Fin.last n) = z then f.map n (fun l => N.coeff (x l.castSucc) (x l.succ)) (φ (x 0))
      else 0 := by
  rw [typeABoxMapOfHom_apply, typeABoxDifferential_apply_eq_sum _ _ hK, Prod.snd_sum]
  refine sum_congr rfl fun n _ => ?_
  rw [Prod.snd_sum]
  exact sum_congr rfl fun x _ => by split_ifs <;> simp

/-- *The box tensor differential of the mapping cone.* When the operations
$`m_{n+1}(\cdot, \delta, \ldots, \delta)` of the matrix module of the mapping cone of {lean}`f`
vanish for $`n \ge K`, its box tensor differential is block triangular: on
$`\psi : X \to M \times M'` it is $`\partial \psi_1` on the first components, and
$`\partial' \psi_2 + T_f \psi_1` on the second. -/
theorem typeABoxDifferential_cone_apply (N : TypeDStructure d ι X)
    (f : UngradedAInfinityRightModuleHom Mm Mm') {K : ℕ}
    (hK : ∀ n, K ≤ n → (f.cone.matrixAct X n fun _ => N.coeff) = 0) (ψ : X → M × M') (z : X) :
    N.typeABoxDifferential f.cone ψ z =
      (N.typeABoxDifferential Mm (fun x => (ψ x).1) z,
        N.typeABoxDifferential Mm' (fun x => (ψ x).2) z +
          N.typeABoxMapOfHom f (fun x => (ψ x).1) z) := by
  -- The operations of the matrix modules of `M` and `M'` are components of those of the cone.
  have hKM : ∀ n, K ≤ n → (Mm.matrixAct X n fun _ => N.coeff) = 0 := fun n hn =>
    LinearMap.ext fun φ => funext fun z => by
      simpa [UngradedAInfinityRightModuleHom.matrixAct_cone_apply] using congrArg (fun χ => (χ z).1)
        (LinearMap.congr_fun (hK n hn) fun x => ((φ x, 0) : M × M'))
  have hKM' : ∀ n, K ≤ n → (Mm'.matrixAct X n fun _ => N.coeff) = 0 := fun n hn =>
    LinearMap.ext fun φ => funext fun z => by
      simpa [UngradedAInfinityRightModuleHom.matrixAct_cone_apply] using congrArg (fun χ => (χ z).2)
        (LinearMap.congr_fun (hK n hn) fun x => ((0, φ x) : M × M'))
  rw [typeABoxDifferential_apply_eq_sum _ _ hK, typeABoxDifferential_apply_eq_sum _ _ hKM,
    typeABoxDifferential_apply_eq_sum _ _ hKM', typeABoxMapOfHom_apply_eq_sum _ _ hK]
  refine Prod.ext ?_ ?_
  · rw [Prod.fst_sum]
    refine sum_congr rfl fun n _ => ?_
    rw [Prod.fst_sum]
    exact sum_congr rfl fun x _ => by split_ifs <;> simp
  · rw [Prod.snd_sum, ← sum_add_distrib]
    refine sum_congr rfl fun n _ => ?_
    rw [Prod.snd_sum, ← sum_add_distrib]
    exact sum_congr rfl fun x _ => by split_ifs <;> simp

/-- The chain map identity from the vanishing of the operations of the matrix module of the cone
and the square-zero box tensor differential of the cone. -/
private theorem typeABoxDifferential_typeABoxMapOfHom_of_bound [CharP R 2]
    (N : TypeDStructure d ι X) (f : UngradedAInfinityRightModuleHom Mm Mm') {K : ℕ}
    (hK : ∀ n, K ≤ n → (f.cone.matrixAct X n fun _ => N.coeff) = 0)
    (h : ∀ ψ, N.typeABoxDifferential f.cone (N.typeABoxDifferential f.cone ψ) = 0) (φ : X → M) :
    N.typeABoxDifferential Mm' (N.typeABoxMapOfHom f φ) =
      N.typeABoxMapOfHom f (N.typeABoxDifferential Mm φ) := by
  funext z
  have hz := congrArg (fun χ => (χ z).2) (h fun x => (φ x, 0))
  simp only [typeABoxDifferential_cone_apply N f hK, Pi.zero_apply, Prod.snd_zero] at hz
  simp only [← Pi.zero_def, map_zero, Pi.zero_apply, zero_add] at hz
  exact (add_eq_zero_iff_eq_of_charTwo R).mp hz

/-- *Morphisms induce chain maps, for a bounded type $`D` structure.* Over a ring of characteristic
two, if the iterates $`\delta^n` of {lean}`N` vanish for all large $`n`, the map $`T_f` induced by a
morphism {lean}`f` of $`A_\infty` modules commutes with the box tensor differentials:
$`\partial' \circ T_f = T_f \circ \partial`, whatever the operations of the modules. -/
theorem typeABoxDifferential_typeABoxMapOfHom_of_isBounded [CharP R 2] (N : TypeDStructure d ι X)
    (f : UngradedAInfinityRightModuleHom Mm Mm') (hN : N.IsBounded) (φ : X → M) :
    N.typeABoxDifferential Mm' (N.typeABoxMapOfHom f φ) =
      N.typeABoxMapOfHom f (N.typeABoxDifferential Mm φ) := by
  obtain ⟨K, hK⟩ := hN.exists_matrixAct_eq_zero
  exact N.typeABoxDifferential_typeABoxMapOfHom_of_bound f (K := K) (hK f.cone)
    (N.typeABoxDifferential_typeABoxDifferential_of_isBounded f.cone hN) φ

/-- *Morphisms induce chain maps, for a type $`D` structure with a height.* Over a ring of
characteristic two, if a height on the generators strictly increases along every nonzero
coefficient of {lean}`N`, then $`\partial' \circ T_f = T_f \circ \partial`. -/
theorem typeABoxDifferential_typeABoxMapOfHom_of_lt [CharP R 2] (N : TypeDStructure d ι X)
    (f : UngradedAInfinityRightModuleHom Mm Mm') (h : X → ℕ)
    (hh : ∀ x y, N.coeff x y ≠ 0 → h x < h y) (φ : X → M) :
    N.typeABoxDifferential Mm' (N.typeABoxMapOfHom f φ) =
      N.typeABoxMapOfHom f (N.typeABoxDifferential Mm φ) :=
  N.typeABoxDifferential_typeABoxMapOfHom_of_isBounded f (N.isBounded_of_lt h hh) φ

/-- *The operations of the matrix module of a mapping cone vanish along $`\delta` from some arity
on* when those of the modules and the components of the morphism do: if {lean}`M`, {lean}`M'` and
{lean}`F` vanish from arity {lean}`K` on, so does $`m_{n+1}(\cdot, \delta, \ldots, \delta)` for the
mapping cone of {lean}`F`. -/
theorem cone_matrixAct_eq_zero_of_act_eq_zero (N : TypeDStructure d ι X)
    {F : UngradedAInfinityRightModuleHom Mm Mm'} {K : ℕ} (hM : ∀ n, K ≤ n → Mm.act n = 0)
    (hM' : ∀ n, K ≤ n → Mm'.act n = 0) (hF : ∀ n, K ≤ n → F.map n = 0) (n : ℕ) (hn : K ≤ n) :
    (F.cone.matrixAct X n fun _ => N.coeff) = 0 := by
  rw [F.cone.matrixAct_eq_zero_of_act_eq_zero X (F.cone_act_eq_zero (hM n hn) (hM' n hn)
    (hF n hn)), zero_apply]

/-- *Morphisms of bounded modules induce chain maps.* Over a ring of characteristic two, if the
operations of {lean}`M` and {lean}`M'` and the components of {lean}`f` vanish from arity {lean}`K`
on, then $`\partial' \circ T_f = T_f \circ \partial`, whatever the type $`D` structure. -/
theorem typeABoxDifferential_typeABoxMapOfHom_of_act_eq_zero [CharP R 2]
    (N : TypeDStructure d ι X) (f : UngradedAInfinityRightModuleHom Mm Mm') {K : ℕ}
    (hM : ∀ n, K ≤ n → Mm.act n = 0) (hM' : ∀ n, K ≤ n → Mm'.act n = 0)
    (hf : ∀ n, K ≤ n → f.map n = 0) (φ : X → M) :
    N.typeABoxDifferential Mm' (N.typeABoxMapOfHom f φ) =
      N.typeABoxMapOfHom f (N.typeABoxDifferential Mm φ) := by
  have hcone (n : ℕ) (hn : K ≤ n) : f.cone.act n = 0 :=
    f.cone_act_eq_zero (hM n hn) (hM' n hn) (hf n hn)
  exact N.typeABoxDifferential_typeABoxMapOfHom_of_bound f (K := K)
    (N.cone_matrixAct_eq_zero_of_act_eq_zero hM hM' hf)
    (N.typeABoxDifferential_typeABoxDifferential_of_act_eq_zero f.cone hcone) φ

/-- *A morphism without higher components acts componentwise.* If $`f_{n+1} = 0` for $`n \ge 1`, the
induced map is $`\varphi \mapsto f_1 \circ \varphi`, when the operations
$`m_{n+1}(\cdot, \delta, \ldots, \delta)` of the matrix module of the mapping cone vanish for
$`n \ge K`. -/
theorem typeABoxMapOfHom_apply_eq_map_zero (N : TypeDStructure d ι X)
    (f : UngradedAInfinityRightModuleHom Mm Mm') (hf : ∀ n, f.map (n + 1) = 0) {K : ℕ}
    (hK : ∀ n, K ≤ n → (f.cone.matrixAct X n fun _ => N.coeff) = 0) (φ : X → M) (z : X) :
    N.typeABoxMapOfHom f φ z = f.map 0 ![] (φ z) := by
  rw [typeABoxMapOfHom_apply_eq_sum (K := K + 1) _ _ fun n hn => hK n (by omega), sum_range_succ',
    sum_eq_zero fun n _ => by simp [hf], zero_add, ← (Equiv.funUnique (Fin 1) X).symm.sum_comp]
  simp [Subsingleton.elim (fun _ : Fin 0 => _) ![]]

/-- *The identity morphism induces the identity*, for a bounded type $`D` structure. -/
theorem typeABoxMapOfHom_id_of_isBounded [CharP R 2] (N : TypeDStructure d ι X)
    (hN : N.IsBounded) : N.typeABoxMapOfHom (UngradedAInfinityRightModuleHom.id Mm) =
      LinearMap.id := by
  obtain ⟨K, hK⟩ := hN.exists_matrixAct_eq_zero
  refine LinearMap.ext fun φ => funext fun z => ?_
  rw [N.typeABoxMapOfHom_apply_eq_map_zero _ UngradedAInfinityRightModuleHom.id_map_add_one
    (hK _)]
  simp

/-- *The identity morphism of a bounded module induces the identity.* If the operations of {lean}`M`
vanish from some arity on, the identity morphism of {lean}`M` induces the identity map of row
vectors, for every type $`D` structure. -/
theorem typeABoxMapOfHom_id_of_act_eq_zero [CharP R 2] (N : TypeDStructure d ι X) {K : ℕ}
    (hM : ∀ n, K ≤ n → Mm.act n = 0) :
    N.typeABoxMapOfHom (UngradedAInfinityRightModuleHom.id Mm) = LinearMap.id := by
  -- The operations of the mapping cone of the identity vanish from arity `K + 1` on, and the
  -- identity has no higher components.
  refine LinearMap.ext fun φ => funext fun z => ?_
  rw [N.typeABoxMapOfHom_apply_eq_map_zero _ UngradedAInfinityRightModuleHom.id_map_add_one
    (N.cone_matrixAct_eq_zero_of_act_eq_zero (K := K + 1) (fun n hn => hM n (by omega))
      (fun n hn => hM n (by omega))
      fun n hn => UngradedAInfinityRightModuleHom.id_map_eq_zero (by omega))]
  simp

/-- *The map induced by a chain map of differential modules.* For an {lean}`A`-linear map {lean}`g`
of differential right modules commuting with the differentials, viewed as a morphism of $`A_\infty`
modules, the induced map on box tensor products is $`\varphi \mapsto g \circ \varphi`, for every
type $`D` structure. -/
theorem typeABoxMapOfHom_toUngradedAInfinityRightModuleHom [CharP R 2] [Module Aᵐᵒᵖ M]
    [IsScalarTower R Aᵐᵒᵖ M] [Module Aᵐᵒᵖ M'] [IsScalarTower R Aᵐᵒᵖ M'] {dM : M →ₗ[R] M}
    {dM' : M' →ₗ[R] M'} (hM : IsUngradedDGRightModule d dM) (hM' : IsUngradedDGRightModule d dM')
    (N : TypeDStructure d ι X) (g : M →ₗ[Aᵐᵒᵖ] M') (hg : ∀ m, g (dM m) = dM' (g m))
    (φ : X → M) :
    N.typeABoxMapOfHom (hM.toUngradedAInfinityRightModuleHom hM' g hg) φ = fun x => g (φ x) := by
  funext z
  have hmap := IsUngradedDGRightModule.toUngradedAInfinityRightModuleHom_map_add_one hM hM' g hg
  -- The operations of differential modules and the components of chain maps vanish from arity 2.
  rw [N.typeABoxMapOfHom_apply_eq_map_zero _ hmap (K := 2)
    (N.cone_matrixAct_eq_zero_of_act_eq_zero
      (fun _ => hM.toUngradedAInfinityRightModule_act_eq_zero_of_two_le)
      (fun _ => hM'.toUngradedAInfinityRightModule_act_eq_zero_of_two_le) fun n hn => ?_)]
  · simp
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact hmap (n + 1)


end TypeDStructure

end TauCeti
