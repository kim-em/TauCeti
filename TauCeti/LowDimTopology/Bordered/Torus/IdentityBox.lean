/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Bordered.Torus.TypeA
public import TauCeti.LowDimTopology.Bordered.Torus.TypeDD
public import TauCeti.LowDimTopology.Bordered.TypeA.OneStrand.LTensor
public import TauCeti.LowDimTopology.Bordered.TypeA.TypeDD
import scripts.DocRoles

set_option doc.verso true

/-!
# The solid-torus type $`A` modules tensored with the identity type $`DD` bimodule

Let $`Z` be the genus-one pointed matched circle, whose points $`0, 1, 2, 3` are matched as
$`\{0, 2\}` and $`\{1, 3\}`, with torus algebra $`A(Z)`, chords
$`\rho_1, \rho_2, \rho_3, \rho_{12}, \rho_{23}, \rho_{123}` and idempotents
$`\iota_0 = I(\{0, 2\})`, $`\iota_1 = I(\{1, 3\})`. In bordered Floer homology, gluing the identity
cobordism of the torus to a bordered solid torus does not change it, and the box tensor product of
the type $`A` module of a bordered manifold with the identity type $`DD` bimodule over $`A(Z)` and
$`A(-Z)` ({name}`TauCeti.StrandsAlgebra.torusIdentityTypeDD`) is a type $`D` structure over $`A(-Z)`
of the same manifold. This file computes this box tensor product algebraically for the two
one-generator solid-torus modules {name}`TauCeti.StrandsAlgebra.torusRho₃Rho₂TypeA` and
{name}`TauCeti.StrandsAlgebra.torusRho₂Rho₁TypeA`.

*Finiteness.* Neither factor is bounded: the module has the nonzero operations
$`m_{n+3}(x, \rho_3, \rho_{23}, \ldots, \rho_{23}, \rho_2) = x` of every arity, and the identity
bimodule has the cycle $`x_0 \to x_1 \to x_0` of nonzero coefficients
({name}`TauCeti.StrandsAlgebra.not_isBounded_torusIdentityTypeDD`). The box tensor product is still
a finite sum. The coefficients of the identity bimodule are the terms $`a(\xi) \otimes a(-\xi)` of
the chords $`\xi` from one generator to the other, which never include the chords $`\rho_{12}` and
$`\rho_{23}` whose ends are matched. The middle inputs of the higher operations of the module are
read along $`\rho_{23}`, or along $`\rho_{12}` for the other module, so its operations of arity at
least four vanish along the coefficients
({name}`TauCeti.StrandsAlgebra.threePointTypeA_lTensor_matrixAct_eq_zero`). This is the finiteness
under which {name}`TauCeti.TypeDStructure.typeABoxTypeD` constructs the box tensor product.

*The result.* Write $`\sigma_1 = (0 \mapsto 1)`, $`\sigma_2 = (1 \mapsto 2)`,
$`\sigma_3 = (2 \mapsto 3)`, $`\sigma_{12} = (0 \mapsto 2)` and $`\sigma_{23} = (1 \mapsto 3)` for
the chords of $`-Z`, whose pairs are again $`\{0, 2\}` and $`\{1, 3\}`; the chords
$`\rho_1, \rho_2, \rho_3` of $`Z` are $`\sigma_3, \sigma_2, \sigma_1` seen from $`-Z`.

* The generator of {forward_lean (ns := TauCeti.StrandsAlgebra)}`torusRho₃Rho₂TypeA` lies over
  $`\iota_0`, so the box tensor product has the single generator $`x \otimes x_0`
  ({forward}`TauCeti.StrandsAlgebra.card_boxGenerators_torusIdentityTypeDD_two`). The only path
  along which the operations of the module do not vanish is $`x_0 \to x_1 \to x_0`, with
  coefficients $`\rho_3 \otimes \sigma_1` and $`\rho_2 \otimes \sigma_2`, where
  $`m_3(x, \rho_3, \rho_2) = x`. So the structure map is
  $`\delta^1 (x \otimes x_0) = \sigma_1 \sigma_2 \otimes (x \otimes x_0) = \sigma_{12} \otimes (x \otimes x_0)`
  ({forward}`TauCeti.StrandsAlgebra.torusRho₃Rho₂BoxIdentityTypeD_coeff`), at the idempotent
  $`\iota_0` of $`-Z`.
* The generator of {forward_lean (ns := TauCeti.StrandsAlgebra)}`torusRho₂Rho₁TypeA` lies over
  $`\iota_1`, so the box tensor product has the single generator $`x \otimes x_1`
  ({forward}`TauCeti.StrandsAlgebra.card_boxGenerators_torusIdentityTypeDD_one`), and the path
  $`x_1 \to x_0 \to x_1` with coefficients $`\rho_2 \otimes \sigma_2` and
  $`\rho_1 \otimes \sigma_3`, where $`m_3(x, \rho_2, \rho_1) = x`, gives
  $`\delta^1 (x \otimes x_1) = \sigma_2 \sigma_3 \otimes (x \otimes x_1) = \sigma_{23} \otimes (x \otimes x_1)`
  ({forward}`TauCeti.StrandsAlgebra.torusRho₂Rho₁BoxIdentityTypeD_coeff`), at the idempotent
  $`\iota_1` of $`-Z`.

These have the shape of the one-generator type $`D` structures $`\delta^1 x = \rho_{12} \otimes x`
and $`\delta^1 y = \rho_{23} \otimes y`
({name (scope := "TauCeti.LowDimTopology.Bordered.Torus.TypeD")}`TauCeti.StrandsAlgebra.torusRho₁₂TypeD`
and
{name (scope := "TauCeti.LowDimTopology.Bordered.Torus.TypeD")}`TauCeti.StrandsAlgebra.torusRho₂₃TypeD`),
written over the algebra of $`-Z`, which has the same points, pairs and chords as $`Z`
({name}`TauCeti.PointedMatchedCircle.genusOne_reverse_pair`).

## Main definitions

* {forward}`TauCeti.StrandsAlgebra.torusRho₃Rho₂BoxIdentityTypeD`,
  {forward}`TauCeti.StrandsAlgebra.torusRho₂Rho₁BoxIdentityTypeD`: the box tensor products of the
  two solid-torus modules with the identity type $`DD` bimodule.

## Main results

* {forward}`TauCeti.StrandsAlgebra.lTensorFinite_torusIdentityTypeDD_torusRho₃Rho₂TypeA`,
  {forward}`TauCeti.StrandsAlgebra.lTensorFinite_torusIdentityTypeDD_torusRho₂Rho₁TypeA`: the
  finiteness {name}`TauCeti.TypeDStructure.LTensorFinite` under which the box tensor products are
  defined, the hypothesis of the general results on {name}`TauCeti.TypeDStructure.typeABoxTypeD`.
* {forward}`TauCeti.StrandsAlgebra.card_boxGenerators_torusIdentityTypeDD_two`,
  {forward}`TauCeti.StrandsAlgebra.card_boxGenerators_torusIdentityTypeDD_one`: each has a single
  generator.
* {forward}`TauCeti.StrandsAlgebra.torusRho₃Rho₂BoxIdentityTypeD_idem`,
  {forward}`TauCeti.StrandsAlgebra.torusRho₂Rho₁BoxIdentityTypeD_idem`: its idempotent.
* {forward}`TauCeti.StrandsAlgebra.torusRho₃Rho₂BoxIdentityTypeD_coeff`,
  {forward}`TauCeti.StrandsAlgebra.torusRho₂Rho₁BoxIdentityTypeD_coeff`: its structure map is
  $`\sigma_{12} \otimes \cdot`, respectively $`\sigma_{23} \otimes \cdot`.

## References

* R. Lipshitz, P. S. Ozsváth and D. P. Thurston, _Bimodules in bordered Heegaard Floer homology_,
  Geom. Topol. *19* (2015), 525–724, [arXiv:1003.0598](https://arxiv.org/abs/1003.0598)
  (the identity type $`DD` bimodule, and the box tensor product of a type $`A` module with a type
  $`DD` bimodule).
* R. Lipshitz, P. S. Ozsváth and D. P. Thurston, _Bordered Heegaard Floer homology_, Mem. Amer.
  Math. Soc. *254* (2018), no. 1216, [arXiv:0810.0687](https://arxiv.org/abs/0810.0687),
  Chapter 11 (the type $`A` modules and type $`D` structures of solid tori).
-/

public section

noncomputable section

open scoped TensorProduct

namespace TauCeti

namespace StrandsAlgebra

open PointedMatchedCircle

variable (R : Type*) [CommRing R] [CharP R 2]

/-! ### Finiteness of the box tensor products -/

omit [CharP R 2] in
/-- The differential of $`A(Z) \otimes A(-Z)` vanishes, since both torus algebras have one strand.
-/
private theorem ungradedTensorDifferential_torus_eq_zero :
    ungradedTensorDifferential (matchedSummandDifferential R genusOne.pair 1)
      (matchedSummandDifferential R genusOne.reverse.pair 1) = 0 :=
  TensorProduct.ext' fun a b => by simp

/-- Two points $`k < j` of $`Z` with the same pair are $`0, 2` or $`1, 3`, so $`\rho_{kj}` is
$`\rho_{12}` or $`\rho_{23}`. -/
private theorem eq_zero_two_or_eq_one_three_of_genusOne_pair_eq {k j : Fin 4} (hkj : k < j)
    (hM : genusOne.pair k = genusOne.pair j) : k = 0 ∧ j = 2 ∨ k = 1 ∧ j = 3 := by
  fin_cases k <;> fin_cases j <;>
    simp_all [genusOne_pair_zero, genusOne_pair_one, genusOne_pair_two, genusOne_pair_three]

omit [CharP R 2] in
/-- The coefficients of the identity type $`DD` bimodule have no component along $`\rho_{12}` or
$`\rho_{23}` in their first factor: these chords have matched ends, and the coefficients are the
terms $`a(\xi) \otimes a(-\xi)` of the chords $`\xi` between the two generators. -/
private theorem lid_rTensor_oneStrandChordCoord_torusIdentityTypeDD_coeff {k j : Fin 4}
    (hkj : k < j) (h : k = 0 ∧ j = 2 ∨ k = 1 ∧ j = 3) (x y : Fin 2) :
    TensorProduct.lid R (matchedSummand R genusOne.reverse.pair 1)
      ((oneStrandChordCoord R genusOne.pair hkj).rTensor _ ((torusIdentityTypeDD R).coeff x y)) =
      0 := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    fin_cases x <;> fin_cases y <;> simp [torusChordTensor_def]

/-- The box tensor product of a module of three points $`k < i < j` of $`Z` with the identity type
$`DD` bimodule is a finite sum. Here $`\rho_{kj}` is $`\rho_{12}` or $`\rho_{23}`, since {lean}`k`
and {lean}`j` are matched, so the operations of the matrix module vanish from arity four on along
the coefficients and their derivatives. -/
theorem threePointTypeA_lTensor_matrixAct_torusIdentityTypeDD_eq_zero
    {k i j : Fin 4} (hki : k < i) (hij : i < j) (hM : genusOne.pair k = genusOne.pair j)
    (hbetween : ∀ m, k < m → m < j → m = i) :
    ∀ n, 3 ≤ n → ∀ F : Fin n → Matrix (Fin 2) (Fin 2)
      (matchedSummand R genusOne.pair 1 ⊗[R] matchedSummand R genusOne.reverse.pair 1),
      (∀ l, F l = (torusIdentityTypeDD R).coeff ∨ F l = (torusIdentityTypeDD R).coeff.map
        (ungradedTensorDifferential (matchedSummandDifferential R genusOne.pair 1)
          (matchedSummandDifferential R genusOne.reverse.pair 1))) →
      ((threePointTypeA R genusOne.pair hki hij hM hbetween).lTensor
        (isUngradedDGAlgebra_matchedSummandDifferential (M := genusOne.reverse.pair) 1)).matrixAct
          (Fin 2) n F = 0 :=
  fun _ hn F hF => threePointTypeA_lTensor_matrixAct_eq_zero _ hn F fun x y => by
    rcases hF ⟨1, by omega⟩ with hl | hl <;> rw [hl]
    · exact lid_rTensor_oneStrandChordCoord_torusIdentityTypeDD_coeff R _
        (eq_zero_two_or_eq_one_three_of_genusOne_pair_eq (hki.trans hij) hM) x y
    · simp [ungradedTensorDifferential_torus_eq_zero]

/-- *The coefficients of the box tensor product of a module of three points with the identity type
$`DD` bimodule.* Let $`M` be the module of three points $`k < i < j` of $`Z`, so that $`\rho_{kj}`
is $`\rho_{12}` or $`\rho_{23}`, and let {lean}`p` and {lean}`q` be generators of the box tensor
product over the same generator {lean}`g` of the bimodule. The only path of generators along which
the operations of $`A(-Z) \otimes R` do not vanish is $`g \to g + 1 \to g`, so the coefficient from
{lean}`p` to {lean}`q` is $`I(g) p(\delta g (g + 1)) r(\delta (g + 1) g)`, where {lean}`p` and $`r`
read the coordinates of $`\rho_{ij}` and $`\rho_{ki}` in the first factor and $`I(g)` is the
idempotent of {lean}`g` on the side of $`-Z`. -/
private theorem typeABoxTypeD_torusIdentityTypeDD_coeff {k i j : Fin 4} {hki : k < i}
    {hij : i < j} {hM : genusOne.pair k = genusOne.pair j} {hbetween : ∀ m, k < m → m < j → m = i}
    {Mm : UngradedAInfinityRightModule (matchedSummandDifferential R genusOne.pair 1) R}
    (hMm' : Mm = threePointTypeA R genusOne.pair hki hij hM hbetween)
    {σ : Unit → Set.range genusOne.pair} (hMm : Mm.IsStrictlyUnital (oneStrandIdem R genusOne.pair))
    (hbd : (torusIdentityTypeDD R).LTensorFinite
      (isUngradedDGAlgebra_matchedSummandDifferential (M := genusOne.reverse.pair) 1) Mm)
    (hιA : ∀ s, matchedSummandDifferential R genusOne.pair 1 (oneStrandIdem R genusOne.pair s) = 0)
    (hidemB : ∀ t, IsIdempotentElem (oneStrandIdem R genusOne.reverse.pair t))
    (hιB : ∀ t, matchedSummandDifferential R genusOne.reverse.pair 1
      (oneStrandIdem R genusOne.reverse.pair t) = 0)
    (hbM : ∀ x s, Mm.act 1 (fun _ => oneStrandIdem R genusOne.pair s)
      (Module.Basis.singleton Unit R x) =
        if σ x = s then Module.Basis.singleton Unit R x else 0)
    {g : Fin 2} (p q : (torusIdentityTypeDD R).boxGenerators σ) (hp : p.val.2 = g)
    (hq : q.val.2 = g) :
    ((torusIdentityTypeDD R).typeABoxTypeD
      (isUngradedDGAlgebra_matchedSummandDifferential (M := genusOne.reverse.pair) 1) hMm hbd hιA
      hidemB hιB hbM).coeff p q =
      oneStrandIdem R genusOne.reverse.pair ((torusIdentityTypeDD R).idem g).2 *
        TensorProduct.lid R _ ((oneStrandChordCoord R genusOne.pair hij).rTensor _
          ((torusIdentityTypeDD R).coeff g (g + 1))) *
        TensorProduct.lid R _ ((oneStrandChordCoord R genusOne.pair hki).rTensor _
          ((torusIdentityTypeDD R).coeff (g + 1) g)) := by
  subst hMm'
  rw [TypeDStructure.typeABoxTypeD_coeff_eq_sum _ _ _ _ _ _ _ (K := 3) fun n hn =>
    threePointTypeA_lTensor_matrixAct_torusIdentityTypeDD_eq_zero R _ _ _ _ n hn _
      fun _ => Or.inl rfl]
  simp only [hp, hq, Module.Basis.singleton_apply, Finset.sum_range_succ, Finset.sum_range_zero,
    zero_add]
  rw [Fintype.sum_eq_zero _ fun y => ?_, Fintype.sum_eq_zero _ fun y => ?_, zero_add, zero_add,
    Fintype.sum_eq_single ![g, g + 1, g] fun y hy => ?_]
  · -- The path `g → g + 1 → g` contributes `m₃(x, δ g (g + 1), δ (g + 1) g)`.
    simp [threePointTypeA_lTensor_act_add_two_tmul]
  · -- Any other path of length two from `g` to `g` stays at `g`, where the coefficient is `0`.
    split_ifs with hy'
    · have hfin : ∀ a b : Fin 2, a = b ∨ a = b + 1 := by decide
      rcases hfin (y 1) g with h1 | h1
      · rw [MultilinearMap.map_coord_zero _ 0 (by simp [hy'.1, h1])]
        simp
      · refine absurd (funext fun l => ?_) hy
        fin_cases l
        exacts [hy'.1, h1, hy'.2]
    · rfl
  · -- A path of length one from `g` to `g` has the coefficient `0`.
    split_ifs with hy'
    · have h2 : y 1 = g := hy'.2
      rw [MultilinearMap.map_coord_zero _ 0 (by simp [hy'.1, h2])]
      simp
    · rfl
  · -- The operation `m₁` of `A(-Z) ⊗ R` vanishes. Its empty input is rewritten as an empty
    -- family of pure tensors, so that `lTensor_act_tmul_tmul` applies.
    rw [show (fun l : Fin 0 => (torusIdentityTypeDD R).coeff (y l.castSucc) (y l.succ)) =
      fun l => (Fin.elim0 l : matchedSummand R genusOne.pair 1) ⊗ₜ[R]
        (Fin.elim0 l : matchedSummand R genusOne.reverse.pair 1) from Subsingleton.elim _ _,
      UngradedAInfinityRightModule.lTensor_act_tmul_tmul]
    simp

/-! ### The module $`m_{n+3}(x, \rho_3, \rho_{23}, \ldots, \rho_{23}, \rho_2) = x` -/

/-- Along the identity type $`DD` bimodule, the operations of the matrix module of
$`A(-Z) \otimes R` for the solid-torus module {name}`torusRho₃Rho₂TypeA` vanish from arity four on:
they read $`\rho_{23}`, which no coefficient involves. -/
theorem lTensorFinite_torusIdentityTypeDD_torusRho₃Rho₂TypeA :
    (torusIdentityTypeDD R).LTensorFinite
      (isUngradedDGAlgebra_matchedSummandDifferential (M := genusOne.reverse.pair) 1)
      (torusRho₃Rho₂TypeA R) := by
  rw [torusRho₃Rho₂TypeA_eq_threePointTypeA]
  exact (TypeDStructure.lTensorFinite_iff ..).2
    ⟨3, threePointTypeA_lTensor_matrixAct_torusIdentityTypeDD_eq_zero R _ _ _ _⟩

/-- *The box tensor product of the solid-torus module {name}`torusRho₃Rho₂TypeA` with the identity
type $`DD` bimodule*, a type $`D` structure over the torus algebra of $`-Z`. The module has the
single generator $`x = 1` over the idempotent $`\iota_0` of $`Z`, the idempotent of the point $`2`,
so the generators of the box tensor product are the generators of the bimodule over $`\iota_0`. It
has the single generator $`x \otimes x_0`
({forward}`TauCeti.StrandsAlgebra.card_boxGenerators_torusIdentityTypeDD_two`) and the structure map
$`\delta^1 (x \otimes x_0) = \sigma_{12} \otimes (x \otimes x_0)`
({forward}`TauCeti.StrandsAlgebra.torusRho₃Rho₂BoxIdentityTypeD_coeff`). -/
def torusRho₃Rho₂BoxIdentityTypeD :
    TypeDStructure (matchedSummandDifferential R genusOne.reverse.pair 1)
      (oneStrandIdem R genusOne.reverse.pair)
      ((torusIdentityTypeDD R).boxGenerators
        fun _ : Unit => (⟨genusOne.pair 2, 2, rfl⟩ : Set.range genusOne.pair)) :=
  (torusIdentityTypeDD R).typeABoxTypeD
    (isUngradedDGAlgebra_matchedSummandDifferential (M := genusOne.reverse.pair) 1)
    (isStrictlyUnital_torusRho₃Rho₂TypeA R)
    (lTensorFinite_torusIdentityTypeDD_torusRho₃Rho₂TypeA R) (fun _ => by simp)
    (isIdempotentElem_oneStrandIdem _) (fun _ => by simp) (bM := Module.Basis.singleton Unit R)
    (fun _ s => by simp [torusRho₃Rho₂TypeA_eq_threePointTypeA, eq_comm])

omit [CharP R 2] in
/-- The generators of the box tensor product lie over the generator $`x_0` of the bimodule. -/
private theorem snd_eq_zero_of_torusRho₃Rho₂
    (p : (torusIdentityTypeDD R).boxGenerators
      fun _ : Unit => (⟨genusOne.pair 2, 2, rfl⟩ : Set.range genusOne.pair)) :
    p.val.2 = 0 := by
  obtain ⟨⟨_, y⟩, hy⟩ := p
  fin_cases y
  · rfl
  · simp [Subtype.ext_iff] at hy

omit [CharP R 2] in
/-- *The box tensor product has the single generator $`x \otimes x_0`.* -/
theorem card_boxGenerators_torusIdentityTypeDD_two :
    Fintype.card ((torusIdentityTypeDD R).boxGenerators
      fun _ : Unit => (⟨genusOne.pair 2, 2, rfl⟩ : Set.range genusOne.pair)) = 1 :=
  Fintype.card_eq_one_iff.2 ⟨⟨((), 0), Subtype.ext (by simp)⟩, fun p =>
    Subtype.ext (Prod.ext rfl (snd_eq_zero_of_torusRho₃Rho₂ R p))⟩

/-- The generator $`x \otimes x_0` lies over the idempotent $`\iota_0 = I(\{0, 2\})` of $`-Z`. -/
@[simp]
theorem torusRho₃Rho₂BoxIdentityTypeD_idem
    (p : (torusIdentityTypeDD R).boxGenerators
      fun _ : Unit => (⟨genusOne.pair 2, 2, rfl⟩ : Set.range genusOne.pair)) :
    (torusRho₃Rho₂BoxIdentityTypeD R).idem p = ⟨genusOne.reverse.pair 0, 0, rfl⟩ := by
  rw [torusRho₃Rho₂BoxIdentityTypeD, TypeDStructure.typeABoxTypeD_idem,
    snd_eq_zero_of_torusRho₃Rho₂ R p, torusIdentityTypeDD_idem_zero]

/-- *The structure map of the box tensor product is
$`\delta^1 (x \otimes x_0) = \sigma_{12} \otimes (x \otimes x_0)`*, where
$`\sigma_{12} = \sigma_1 \sigma_2` is the chord from $`0` to $`2` of $`-Z`. It comes from the path
$`x_0 \to x_1 \to x_0` of the identity bimodule, with coefficients $`\rho_3 \otimes \sigma_1` and
$`\rho_2 \otimes \sigma_2`, and the operation $`m_3(x, \rho_3, \rho_2) = x`. -/
@[simp]
theorem torusRho₃Rho₂BoxIdentityTypeD_coeff
    (p q : (torusIdentityTypeDD R).boxGenerators
      fun _ : Unit => (⟨genusOne.pair 2, 2, rfl⟩ : Set.range genusOne.pair)) :
    (torusRho₃Rho₂BoxIdentityTypeD R).coeff p q =
      oneStrandChord R genusOne.reverse.pair (by decide : (0 : Fin 4) < 2) := by
  rw [torusRho₃Rho₂BoxIdentityTypeD, typeABoxTypeD_torusIdentityTypeDD_coeff R
    (torusRho₃Rho₂TypeA_eq_threePointTypeA R) _ _ _ _ _ _ p q
    (snd_eq_zero_of_torusRho₃Rho₂ R p) (snd_eq_zero_of_torusRho₃Rho₂ R q)]
  simp [torusChordTensor_def]

/-! ### The module $`m_{n+3}(x, \rho_2, \rho_{12}, \ldots, \rho_{12}, \rho_1) = x` -/

/-- Along the identity type $`DD` bimodule, the operations of the matrix module of
$`A(-Z) \otimes R` for the solid-torus module {name}`torusRho₂Rho₁TypeA` vanish from arity four on:
they read $`\rho_{12}`, which no coefficient involves. -/
theorem lTensorFinite_torusIdentityTypeDD_torusRho₂Rho₁TypeA :
    (torusIdentityTypeDD R).LTensorFinite
      (isUngradedDGAlgebra_matchedSummandDifferential (M := genusOne.reverse.pair) 1)
      (torusRho₂Rho₁TypeA R) := by
  rw [torusRho₂Rho₁TypeA_eq_threePointTypeA]
  exact (TypeDStructure.lTensorFinite_iff ..).2
    ⟨3, threePointTypeA_lTensor_matrixAct_torusIdentityTypeDD_eq_zero R _ _ _ _⟩

/-- *The box tensor product of the solid-torus module {name}`torusRho₂Rho₁TypeA` with the identity
type $`DD` bimodule*, a type $`D` structure over the torus algebra of $`-Z`. The module has the
single generator $`x = 1` over the idempotent $`\iota_1` of $`Z`, the idempotent of the point $`1`,
so the generators of the box tensor product are the generators of the bimodule over $`\iota_1`. It
has the single generator $`x \otimes x_1`
({forward}`TauCeti.StrandsAlgebra.card_boxGenerators_torusIdentityTypeDD_one`) and the structure map
$`\delta^1 (x \otimes x_1) = \sigma_{23} \otimes (x \otimes x_1)`
({forward}`TauCeti.StrandsAlgebra.torusRho₂Rho₁BoxIdentityTypeD_coeff`). -/
def torusRho₂Rho₁BoxIdentityTypeD :
    TypeDStructure (matchedSummandDifferential R genusOne.reverse.pair 1)
      (oneStrandIdem R genusOne.reverse.pair)
      ((torusIdentityTypeDD R).boxGenerators
        fun _ : Unit => (⟨genusOne.pair 1, 1, rfl⟩ : Set.range genusOne.pair)) :=
  (torusIdentityTypeDD R).typeABoxTypeD
    (isUngradedDGAlgebra_matchedSummandDifferential (M := genusOne.reverse.pair) 1)
    (isStrictlyUnital_torusRho₂Rho₁TypeA R)
    (lTensorFinite_torusIdentityTypeDD_torusRho₂Rho₁TypeA R) (fun _ => by simp)
    (isIdempotentElem_oneStrandIdem _) (fun _ => by simp) (bM := Module.Basis.singleton Unit R)
    (fun _ s => by simp [torusRho₂Rho₁TypeA_eq_threePointTypeA, eq_comm])

omit [CharP R 2] in
/-- The generators of the box tensor product lie over the generator $`x_1` of the bimodule. -/
private theorem snd_eq_one_of_torusRho₂Rho₁
    (p : (torusIdentityTypeDD R).boxGenerators
      fun _ : Unit => (⟨genusOne.pair 1, 1, rfl⟩ : Set.range genusOne.pair)) :
    p.val.2 = 1 := by
  obtain ⟨⟨_, y⟩, hy⟩ := p
  fin_cases y
  · simp [Subtype.ext_iff] at hy
  · rfl

omit [CharP R 2] in
/-- *The box tensor product has the single generator $`x \otimes x_1`.* -/
theorem card_boxGenerators_torusIdentityTypeDD_one :
    Fintype.card ((torusIdentityTypeDD R).boxGenerators
      fun _ : Unit => (⟨genusOne.pair 1, 1, rfl⟩ : Set.range genusOne.pair)) = 1 :=
  Fintype.card_eq_one_iff.2 ⟨⟨((), 1), Subtype.ext (by simp)⟩, fun p =>
    Subtype.ext (Prod.ext rfl (snd_eq_one_of_torusRho₂Rho₁ R p))⟩

/-- The generator $`x \otimes x_1` lies over the idempotent $`\iota_1 = I(\{1, 3\})` of $`-Z`. -/
@[simp]
theorem torusRho₂Rho₁BoxIdentityTypeD_idem
    (p : (torusIdentityTypeDD R).boxGenerators
      fun _ : Unit => (⟨genusOne.pair 1, 1, rfl⟩ : Set.range genusOne.pair)) :
    (torusRho₂Rho₁BoxIdentityTypeD R).idem p = ⟨genusOne.reverse.pair 1, 1, rfl⟩ := by
  rw [torusRho₂Rho₁BoxIdentityTypeD, TypeDStructure.typeABoxTypeD_idem,
    snd_eq_one_of_torusRho₂Rho₁ R p, torusIdentityTypeDD_idem_one]

/-- *The structure map of the box tensor product is
$`\delta^1 (x \otimes x_1) = \sigma_{23} \otimes (x \otimes x_1)`*, where
$`\sigma_{23} = \sigma_2 \sigma_3` is the chord from $`1` to $`3` of $`-Z`. It comes from the path
$`x_1 \to x_0 \to x_1` of the identity bimodule, with coefficients $`\rho_2 \otimes \sigma_2` and
$`\rho_1 \otimes \sigma_3`, and the operation $`m_3(x, \rho_2, \rho_1) = x`. -/
@[simp]
theorem torusRho₂Rho₁BoxIdentityTypeD_coeff
    (p q : (torusIdentityTypeDD R).boxGenerators
      fun _ : Unit => (⟨genusOne.pair 1, 1, rfl⟩ : Set.range genusOne.pair)) :
    (torusRho₂Rho₁BoxIdentityTypeD R).coeff p q =
      oneStrandChord R genusOne.reverse.pair (by decide : (1 : Fin 4) < 3) := by
  rw [torusRho₂Rho₁BoxIdentityTypeD, typeABoxTypeD_torusIdentityTypeDD_coeff R
    (torusRho₂Rho₁TypeA_eq_threePointTypeA R) _ _ _ _ _ _ p q
    (snd_eq_one_of_torusRho₂Rho₁ R p) (snd_eq_one_of_torusRho₂Rho₁ R q)]
  simp [torusChordTensor_def]

end StrandsAlgebra

end TauCeti
