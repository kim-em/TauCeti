/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Bordered.TypeA.Hom
import TauCeti.Algebra.Homology.AInfinity.Module.Right.Hom.Ungraded.TwistedDifferential
import scripts.DocRoles

set_option doc.verso true

/-!
# Composites of morphisms of type $`A` modules on box tensor products

A morphism $`f` of $`A_\infty` modules from $`M` to $`M'` induces the map
$`T_f (m \otimes x) = \sum_k (f_{k+1} \otimes 1) (m \otimes \delta^k (x))` from $`M \boxtimes N` to
$`M' \boxtimes N`, for a type $`D` structure $`N` ({name}`TauCeti.TypeDStructure.typeABoxMapOfHom`).
This file shows that the map of a composite is the composite of the maps:
$`T_{g \circ f} = T_g \circ T_f`, for the composite
{name}`TauCeti.UngradedAInfinityRightModuleHom.comp` of morphisms of $`A_\infty` modules, when the
type $`D` structure is bounded or the modules and the morphisms are.

On row vectors $`\varphi : X \to M`, $`T_f \varphi` is the sum over $`n` of the maps $`P^f_n` whose
$`z`-component is the sum, over the paths of generators $`x_0 \to \cdots \to x_n = z`, of
$`f_{n+1}(\varphi x_0, \delta x_0 x_1, \ldots)`. A path of length $`n` from $`x_0` to $`z` is a path
of length $`k` followed by a path of length $`n - k`, and the component $`(g \circ f)_{n+1}` is the
sum over $`k` of $`g_{n-k+1}` after $`f_{k+1}`, so
$`P^{g \circ f}_n = \sum_{k \le n} P^g_{n-k} \circ P^f_k`. Summing over $`n` gives
$`T_{g \circ f} = T_g \circ T_f`, as for the square of a twisted differential
({name}`TauCeti.UngradedAInfinityRightModule.twistedDifferential_twistedDifferential_eq_sum`). This
argument never uses the structure equation of $`\delta`, so it is proved for the differentials of
the matrix modules of the mapping cones twisted by any matrix
({name}`TauCeti.UngradedAInfinityRightModuleHom.snd_twistedDifferential_cone_comp`, in
{module}`TauCeti.Algebra.Homology.AInfinity.Module.Right.Hom.Ungraded.TwistedDifferential`), and
this file specializes it to the coefficient matrix of a type $`D` structure.

Together with the identity $`T_{id} = id`
({name}`TauCeti.TypeDStructure.typeABoxMapOfHom_id_of_isBounded`), this makes
$`M \mapsto M \boxtimes N` functorial in morphisms of type $`A` modules, for a bounded type $`D`
structure: morphisms $`f : M \to M'` and $`g : M' \to M` induce maps whose composites
$`T_g \circ T_f` and $`T_f \circ T_g` are the maps of $`g \circ f` and $`f \circ g`. This reduces
the invariance of the box tensor product under homotopy equivalences of type $`A` modules to the
fact that homotopic morphisms induce homotopic maps.

## Main results

* {forward}`TauCeti.TypeDStructure.typeABoxMapOfHom_comp_of_isBounded`:
  $`T_{g \circ f} = T_g \circ T_f` for a bounded type $`D` structure.
* {forward}`TauCeti.TypeDStructure.typeABoxMapOfHom_comp_of_lt`: the same for a type $`D` structure
  whose coefficients increase a height on its generators.
* {forward}`TauCeti.TypeDStructure.typeABoxMapOfHom_comp_of_act_eq_zero`: the same when the
  operations of the modules and the components of the morphisms vanish from some arity on.

## References

* R. Lipshitz, P. S. Ozsváth and D. P. Thurston, _Bordered Heegaard Floer homology_, Mem. Amer.
  Math. Soc. *254* (2018), no. 1216, [arXiv:0810.0687](https://arxiv.org/abs/0810.0687), Chapter 2
  (morphisms of $`A_\infty` modules over $`\mathbb{F}_2`, their composition, and the box tensor
  product with its functoriality).
-/

public section

open Finset

namespace TauCeti

namespace TypeDStructure

variable {R A M M' M'' : Type*} [CommRing R] [Ring A] [Algebra R A] [AddCommGroup M] [Module R M]
  [AddCommGroup M'] [Module R M'] [AddCommGroup M''] [Module R M''] {d : A →ₗ[R] A} {S : Type*}
  {ι : S → A} {X : Type*} [Fintype X] [DecidableEq X] {Mm : UngradedAInfinityRightModule d M}
  {Mm' : UngradedAInfinityRightModule d M'} {Mm'' : UngradedAInfinityRightModule d M''}

/-- The map of a composite is the composite of the maps, when the operations of the matrix modules
of the mapping cones of {lean}`f`, {lean}`g` and $`g \circ f` along $`\delta` vanish from arity
{lean}`K` on. -/
private theorem typeABoxMapOfHom_comp_of_bound [CharP R 2] (N : TypeDStructure d ι X)
    (g : UngradedAInfinityRightModuleHom Mm' Mm'') (f : UngradedAInfinityRightModuleHom Mm Mm')
    {K : ℕ} (hf : ∀ n, K ≤ n → (f.cone.matrixAct X n fun _ => N.coeff) = 0)
    (hg : ∀ n, K ≤ n → (g.cone.matrixAct X n fun _ => N.coeff) = 0)
    (hgf : ∀ n, K ≤ n → ((g.comp f).cone.matrixAct X n fun _ => N.coeff) = 0) :
    N.typeABoxMapOfHom (g.comp f) = N.typeABoxMapOfHom g ∘ₗ N.typeABoxMapOfHom f :=
  LinearMap.ext fun φ => funext fun z => by
    simp only [LinearMap.comp_apply, typeABoxMapOfHom_apply, typeABoxDifferential_def]
    exact UngradedAInfinityRightModuleHom.snd_twistedDifferential_cone_comp N.coeff g f hf hg hgf
      φ z

/-- *The map of a composite is the composite of the maps*, for a bounded type $`D` structure. Over a
ring of characteristic two, if the iterates $`\delta^n` of {lean}`N` vanish for all large $`n`, then
$`T_{g \circ f} = T_g \circ T_f` for morphisms {lean}`f` from {lean}`M` to {lean}`M'` and {lean}`g`
from {lean}`M'` to {lean}`M''` of $`A_\infty` modules, whatever their operations. -/
theorem typeABoxMapOfHom_comp_of_isBounded [CharP R 2] (N : TypeDStructure d ι X)
    (g : UngradedAInfinityRightModuleHom Mm' Mm'') (f : UngradedAInfinityRightModuleHom Mm Mm')
    (hN : N.IsBounded) :
    N.typeABoxMapOfHom (g.comp f) = N.typeABoxMapOfHom g ∘ₗ N.typeABoxMapOfHom f := by
  obtain ⟨K, hK⟩ := N.isBounded_iff.mp hN
  exact N.typeABoxMapOfHom_comp_of_bound g f
    (fun n hn => N.matrixAct_eq_zero_of_iteratedCoeff_eq_zero _ (hK n hn) fun _ => Or.inl rfl)
    (fun n hn => N.matrixAct_eq_zero_of_iteratedCoeff_eq_zero _ (hK n hn) fun _ => Or.inl rfl)
    (fun n hn => N.matrixAct_eq_zero_of_iteratedCoeff_eq_zero _ (hK n hn) fun _ => Or.inl rfl)

/-- *The map of a composite is the composite of the maps*, for a type $`D` structure with a
height. Over a ring of characteristic two, if a height on the generators strictly increases
along every nonzero coefficient of {lean}`N`, then $`T_{g \circ f} = T_g \circ T_f`. -/
theorem typeABoxMapOfHom_comp_of_lt [CharP R 2] (N : TypeDStructure d ι X)
    (g : UngradedAInfinityRightModuleHom Mm' Mm'') (f : UngradedAInfinityRightModuleHom Mm Mm')
    (h : X → ℕ) (hh : ∀ x y, N.coeff x y ≠ 0 → h x < h y) :
    N.typeABoxMapOfHom (g.comp f) = N.typeABoxMapOfHom g ∘ₗ N.typeABoxMapOfHom f :=
  N.typeABoxMapOfHom_comp_of_isBounded g f (N.isBounded_of_lt h hh)

/-- *The map of a composite of bounded morphisms is the composite of the maps.* Over a ring of
characteristic two, if the operations of {lean}`M`, {lean}`M'` and {lean}`M''` and the components of
{lean}`f` and {lean}`g` vanish from arity {lean}`K` on, then $`T_{g \circ f} = T_g \circ T_f`,
whatever the type $`D` structure. -/
theorem typeABoxMapOfHom_comp_of_act_eq_zero [CharP R 2] (N : TypeDStructure d ι X)
    (g : UngradedAInfinityRightModuleHom Mm' Mm'') (f : UngradedAInfinityRightModuleHom Mm Mm')
    {K : ℕ} (hM : ∀ n, K ≤ n → Mm.act n = 0) (hM' : ∀ n, K ≤ n → Mm'.act n = 0)
    (hM'' : ∀ n, K ≤ n → Mm''.act n = 0) (hf : ∀ n, K ≤ n → f.map n = 0)
    (hg : ∀ n, K ≤ n → g.map n = 0) :
    N.typeABoxMapOfHom (g.comp f) = N.typeABoxMapOfHom g ∘ₗ N.typeABoxMapOfHom f := by
  -- All the operations involved vanish from arity `K + K` on.
  refine N.typeABoxMapOfHom_comp_of_bound g f (K := K + K) (fun n hn => ?_) (fun n hn => ?_)
    fun n hn => ?_
  · rw [UngradedAInfinityRightModule.matrixAct_eq_zero_of_act_eq_zero _ X
      (f.cone_act_eq_zero (hM n (by omega)) (hM' n (by omega)) (hf n (by omega))), zero_apply]
  · rw [UngradedAInfinityRightModule.matrixAct_eq_zero_of_act_eq_zero _ X
      (g.cone_act_eq_zero (hM' n (by omega)) (hM'' n (by omega)) (hg n (by omega))), zero_apply]
  · rw [UngradedAInfinityRightModule.matrixAct_eq_zero_of_act_eq_zero _ X
      ((g.comp f).cone_act_eq_zero (hM n (by omega)) (hM'' n (by omega))
        (g.comp_map_eq_zero f hf hg hn)), zero_apply]

end TypeDStructure

end TauCeti
