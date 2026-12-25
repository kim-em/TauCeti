/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.Congruence
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.Floor.Weyl
public import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.SiegelTransvection
import TauCeti.Algebra.Star.Pi
import scripts.DocRoles

set_option doc.verso true

/-!
# The Heisenberg groups of the floors of the split unitary group

Let $`R` be a commutative star ring with a fixed element $`\tau` satisfying
{forward_lean}`τ + star τ = 1` (for example $`\tau = 1 / 2` when $`2` is invertible), and let
$`h(v, w) = \operatorname{star}(v) \cdot \operatorname{splitGram}(\varrho, T)\, w` be the hermitian
form defined by $`\operatorname{splitGram}(\varrho, T)` for a hermitian middle block $`T`, on the
basis $`e_0, \dots, e_{\varrho-1}, (\text{middle}), e^*_0, \dots, e^*_{\varrho-1}`. Write $`V_l` for
the span of the basis vectors of floor at least $`l`, $`w(e^*_a)` for the entry of a vector $`w` at
$`e^*_a`, and $`H_l`, $`\mathcal{N}_{<l}`, $`\mathcal{N}_l`, $`Q_l`, $`U`, $`H` and $`S` for the
subgroups of the unitary group defined in
{module}`TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.Basic` and
{module}`TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.Floor.Basic`.

For a floor $`a : \operatorname{Fin}(\varrho)`, a vector $`v` with $`v(e^*_a) = 0`, and a
skew-adjoint scalar $`\beta` ({forward_lean}`star β = -β`), the choice of $`\tau` makes
$`\beta - \tau \cdot h(v, v)` admissible for every skew-adjoint $`\beta`, so the Siegel
transformation $`\nu_a(v, \beta) = S(e_a, v, \beta - \tau \cdot h(v, v))`
({forward}`TauCeti.floorHeisenbergElement`) lies in
$`\operatorname{unitaryGroupOf}(\operatorname{splitGram}(\varrho, T))`. It is the isometry
$`w \mapsto w + w(e^*_a) v + ((\beta - \tau h(v, v)) w(e^*_a) - h(v, w)) e_a`. This file shows that
these elements make up the floor group $`\mathcal{N}_a`, that is
{forward_lean}`TauCeti.floorUnipotent ϱ T a`, and that the floor groups factor $`\mathcal{N}_{<j}`,
the unipotent Bessel group $`U` and the Bessel subgroup $`S`:

* $`\nu_a(v, \beta) \in \mathcal{N}_a` when $`v \in V_{a+1}`, and every element of $`\mathcal{N}_a`
  is some such $`\nu_a(v, \beta)`, with unique parameters;
* $`\nu_a(0, 0) = 1`,
  $`\nu_a(v, \beta)\, \nu_a(v', \beta') = \nu_a(v + v', \beta + \beta' + \tau h(v', v) - \operatorname{star}(\tau h(v', v)))`
  and the inverse formula;
* $`u \mapsto u e^*_a` is a bijection from $`\mathcal{N}_a` onto the vectors $`y \in V_a` with
  $`h(y, y) = 0` and $`h(e_a, y) = 1`;
* every $`u \in \mathcal{N}_{<j}` is a product $`u_0 u_1 \cdots u_{j-1}` with
  $`u_l \in \mathcal{N}_l` and unique factors; in particular
  $`U = \mathcal{N}_0 \cdots \mathcal{N}_{\varrho-1}` with unique factors;
* $`S = U H`.

The split form need not be invertible. Only the parametrisation by $`\beta` needs $`\tau`: the
structural results use the Siegel transformations $`S(e_a, v, c)` with
$`c + \operatorname{star}(c) + h(v, v) = 0`, which lie in $`\mathcal{N}_a` as well. These
factorisations are the induction along the floors on which the big cell of the unitary group and the
invariant measures on $`U` are built; that $`S` normalises $`U^0` is
{name}`TauCeti.besselS_le_normalizer_besselU0`.

## Main definitions

* {forward}`TauCeti.floorHeisenbergElement`: the Heisenberg element $`\nu_a(v, \beta)`.

## Main results

* {forward}`TauCeti.floorHeisenbergElement_mulVec`,
  {forward}`TauCeti.floorHeisenbergElement_mulVec_single_eStar`,
  {forward}`TauCeti.floorHeisenbergElement_apply`: the action and the entries of $`\nu_a(v, \beta)`.
* {forward}`TauCeti.floorHeisenbergElement_zero`,
  {forward}`TauCeti.floorHeisenbergElement_mul_floorHeisenbergElement`,
  {forward}`TauCeti.floorHeisenbergElement_inv`,
  {forward}`Matrix.IsHermitian.mul_floorHeisenbergElement`: the group law in the parameters and
  conjugation by an isometry fixing $`e_a`; {forward}`TauCeti.floorHeisenbergElement_inj`: the
  parameters are unique when $`v (e_a) = 0`.
* {forward}`TauCeti.siegelTransvection_single_inl_mulVec`,
  {forward}`TauCeti.siegelTransvection_single_inl_mulVec_single_eStar`,
  {forward}`TauCeti.siegelTransvection_single_inl_apply`,
  {forward}`TauCeti.siegelTransvection_single_inl_mem_floorUnipotent`: the action and the entries of
  the Siegel transformation $`S(e_a, v, c)`, which lies in $`\mathcal{N}_a` when $`v` vanishes on
  the floors below $`a` and at $`e^*_a`.
* {forward}`TauCeti.floorHeisenbergElement_mem_floorUnipotent`,
  {forward}`TauCeti.mem_floorUnipotent_iff_exists_eq_floorHeisenbergElement`: $`\mathcal{N}_a` is
  the set of the $`\nu_a(v, \beta)` with $`v \in V_{a+1}`.
* {forward}`TauCeti.bijOn_mulVec_eStar_floorUnipotent`: $`u \mapsto u e^*_a` maps $`\mathcal{N}_a`
  bijectively onto the isotropic $`y \in V_a` with $`h(e_a, y) = 1`.
* {forward}`TauCeti.bijOn_smul_mulVec_eStar_floorUnipotent`,
  {forward}`TauCeti.bijOn_inv_floorWeylElement_mul_inv_mulVec_single_inl`: with the Weyl element
  $`w_a(c)` of one floor ({name}`TauCeti.floorWeylElement`), the maps $`(c, u) \mapsto c (u e^*_a)`
  and $`(c, n) \mapsto (w_a(c)^{-1} n)^{-1} e_a` are bijections from $`R^x \times \mathcal{N}_a`
  onto the isotropic $`y \in V_a` for which $`h(e_a, y)` is a unit. This is the change of variables
  through which the measure of a floor, the image of a measure on $`R^x \times \mathcal{N}_a` under
  $`(c, n) \mapsto w_a(c)^{-1} n`, is read on the isotropic vectors by
  $`\sigma \mapsto \sigma^{-1} e_a`.
* {forward}`TauCeti.exists_mem_floorFixingSubgroup_mul_mem_floorUnipotent`,
  {forward}`TauCeti.exists_mem_floorFixingSubgroup_mul_mem_unipotentBelow`: an element of $`Q_j` is
  $`\gamma \nu` with $`\gamma \in H_j` and $`\nu \in \mathcal{N}_{<j}`, obtained by peeling off one
  floor at a time.
* {forward}`TauCeti.existsUnique_prod_ofFn_of_mem_unipotentBelow`,
  {forward}`TauCeti.existsUnique_prod_ofFn_of_mem_besselU`:
  $`\mathcal{N}_{<j} = \mathcal{N}_0 \cdots \mathcal{N}_{j-1}` and
  $`U = \mathcal{N}_0 \cdots \mathcal{N}_{\varrho-1}`, with unique factors.
* {forward}`TauCeti.mem_besselS_iff_exists_mul`: $`S = U H`.
* {forward}`TauCeti.mem_besselCongruenceSubgroup_one_of_mem_floorUnipotent`: over a subring
  $`\mathcal{O}` stable under the involution such that the split form has entries in $`\mathcal{O}`,
  an element of $`\mathcal{N}_a` whose image of $`e^*_a` has entries in $`\mathcal{O}` lies in
  $`K_{\mathcal{O}}(1)`, that is {forward_lean}`TauCeti.besselCongruenceSubgroup ϱ T 𝒪 1`.

## References

The definition of $`\nu_a(v, \beta)` and the plan of the proofs follow the Lean project grh-lean
(https://github.com/lsernau/grh-lean, [72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1],
Apache 2.0, Copyright 2026 Anthropic, PBC), file
[src/Lib/DiscreteSeries/Bruhat/FloorMeasures.lean][FloorMeasures] (declarations the source's
definition of the Heisenberg element, its lemma on the action of the Heisenberg element, its
multiplication lemma for Heisenberg elements, its lemma that Heisenberg elements lie in the floor
unipotent group, its lemma realising a vector as the image of $`e^*_a` under a Heisenberg element,
its lemma that every element of a floor group is a Heisenberg element, its bijection lemma for the
image of $`e^*_a`, its lemma producing a Heisenberg element in a floor group, its factorisation
lemma through a floor unipotent group, its factorisation lemma through the unipotent group below a
floor, its unique product decomposition of the unipotent group below a floor, its unique product
decomposition of the unipotent Bessel group, its description of the Bessel subgroup $`S`), and file
[src/Lib/DiscreteSeries/Bruhat/BigCell.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/src/Lib/DiscreteSeries/Bruhat/BigCell.lean)
(declaration the source's lemma on Heisenberg elements in the integral group, for the integrality of
the elements of $`\mathcal{N}_a`). The floor change of variables is written here from
{forward}`TauCeti.bijOn_mulVec_eStar_floorUnipotent`.
* M. Eichler, _Quadratische Formen und orthogonale Gruppen_, Grundlehren der mathematischen
  Wissenschaften 63, Springer (1952), for Eichler transformations.

[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
[FloorMeasures]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/DiscreteSeries/Bruhat/FloorMeasures.lean
-/

public section

open Matrix

namespace TauCeti

/-! ### The Siegel transformations $`S(e_a, v, c)` -/

section SiegelAction

variable {R μ : Type*} [CommRing R] [StarRing R] [Fintype μ] [DecidableEq μ]
  {ϱ : ℕ} {T : Matrix μ μ R} {a : Fin ϱ}

/-- The Siegel transformation $`S(e_a, v, c)` of the split form sends {lean}`w` to
$`w + w(e^*_a) v + (c\, w(e^*_a) - h(v, w)) e_a`. -/
theorem siegelTransvection_single_inl_mulVec (v : SplitIndex ϱ μ → R) (c : R)
    (w : SplitIndex ϱ μ → R) :
    (splitGram ϱ T).siegelTransvection (starRingEnd R) 1 (Pi.single (.inl a) 1) v c *ᵥ w =
      w + w (.inr (.inr a)) • v +
        (c * w (.inr (.inr a)) - star v ⬝ᵥ splitGram ϱ T *ᵥ w) • Pi.single (.inl a) 1 := by
  rw [siegelTransvection_mulVec, starRingEnd_comp_eq_star, starRingEnd_comp_eq_star,
    star_single_inl_dotProduct_splitGram_mulVec]
  module

/-- The Siegel transformation $`S(e_a, v, c)` of the split form sends $`e^*_a` to
$`e^*_a + v + (c - \operatorname{star}(v(e_a))) e_a`. -/
theorem siegelTransvection_single_inl_mulVec_single_eStar (v : SplitIndex ϱ μ → R) (c : R) :
    (splitGram ϱ T).siegelTransvection (starRingEnd R) 1 (Pi.single (.inl a) 1) v c *ᵥ
        Pi.single (.inr (.inr a)) 1 =
      Pi.single (.inr (.inr a)) 1 + v + (c - star (v (.inl a))) • Pi.single (.inl a) 1 := by
  rw [siegelTransvection_single_inl_mulVec, Pi.single_eq_same, one_smul, mul_one,
    dotProduct_mulVec, dotProduct_single_one, vecMul_splitGram_apply_eStar, Pi.star_apply]

/-- The entry $`(i, j)` of the Siegel transformation $`S(e_a, v, c)` of the split form is
$`\delta_{ij} + \delta_{e^*_a, j} (v_i + c\, \delta_{i, e_a}) - (\operatorname{star}(v) J)_j \delta_{i, e_a}`,
where {name}`J` is the Gram matrix of the split form. -/
theorem siegelTransvection_single_inl_apply (v : SplitIndex ϱ μ → R) (c : R)
    (i j : SplitIndex ϱ μ) :
    (splitGram ϱ T).siegelTransvection (starRingEnd R) 1 (Pi.single (.inl a) 1) v c i j =
      (1 : Matrix (SplitIndex ϱ μ) (SplitIndex ϱ μ) R) i j +
        (1 : Matrix (SplitIndex ϱ μ) (SplitIndex ϱ μ) R) (.inr (.inr a)) j *
          (v i + c * (1 : Matrix (SplitIndex ϱ μ) (SplitIndex ϱ μ) R) i (.inl a)) -
        (star v ᵥ* splitGram ϱ T) j *
          (1 : Matrix (SplitIndex ϱ μ) (SplitIndex ϱ μ) R) i (.inl a) := by
  have h := congrFun (siegelTransvection_single_inl_mulVec (T := T) (a := a) v c (Pi.single j 1)) i
  rw [mulVec_single_one, col_apply] at h
  rw [h, dotProduct_mulVec (star v) _ (Pi.single j 1), dotProduct_single_one]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  rw [Matrix.one_apply, Matrix.one_apply, Matrix.one_apply]
  ring

end SiegelAction

section SplitIndex

variable {R μ : Type*} [CommRing R] [StarRing R] [Fintype μ] [DecidableEq μ]
  {ϱ : ℕ} {T : Matrix μ μ R}

omit [DecidableEq μ] in
private lemma heisenberg_param_admissible (hT : T.IsHermitian) {τ β : R} (hτ : τ + star τ = 1)
    (hβ : star β = -β) (v : SplitIndex ϱ μ → R) :
    (β - τ * (star v ⬝ᵥ splitGram ϱ T *ᵥ v)) + star (β - τ * (star v ⬝ᵥ splitGram ϱ T *ᵥ v)) +
        star v ⬝ᵥ splitGram ϱ T *ᵥ v = 0 := by
  simp only [star_sub, star_mul', hβ,
    (isHermitian_hyperbolicGram hT).star_dotProduct_mulVec_comm v v]
  linear_combination -(star v ⬝ᵥ splitGram ϱ T *ᵥ v) * hτ

/-- *The Heisenberg element of floor {lean}`a`*: the Siegel transformation
$`S(e_a, v, \beta - \tau \cdot h(v, v))` in {lean}`Matrix.unitaryGroupOf (TauCeti.splitGram ϱ T)`.
-/
def floorHeisenbergElement (hT : T.IsHermitian) {τ : R} (hτ : τ + star τ = 1) (a : Fin ϱ)
    {v : SplitIndex ϱ μ → R} (hv : v (.inr (.inr a)) = 0) {β : R} (hβ : star β = -β) :
    unitaryGroupOf (splitGram ϱ T) :=
  unitaryGroupOf.siegelTransvection (isHermitian_hyperbolicGram hT)
    (by rw [star_single_inl_dotProduct_splitGram_mulVec T a, Pi.single_eq_of_ne (by simp)])
    (by rw [star_single_inl_dotProduct_splitGram_mulVec, hv])
    (heisenberg_param_admissible hT hτ hβ v)

/-- Equal parameters yield equal floor Heisenberg elements. -/
theorem floorHeisenbergElement_congr (hT : T.IsHermitian) {τ : R} (hτ : τ + star τ = 1)
    (a : Fin ϱ) {v v' : SplitIndex ϱ μ → R} (hv : v (.inr (.inr a)) = 0)
    (hv' : v' (.inr (.inr a)) = 0) {β β' : R} (hβ : star β = -β) (hβ' : star β' = -β')
    (hvv' : v = v') (hββ' : β = β') :
    floorHeisenbergElement hT hτ a hv hβ = floorHeisenbergElement hT hτ a hv' hβ' := by
  subst hvv' hββ'
  rfl

/-- Explicit action of {name}`TauCeti.floorHeisenbergElement` on a vector {lean}`w`. -/
theorem floorHeisenbergElement_mulVec (hT : T.IsHermitian) {τ : R} (hτ : τ + star τ = 1)
    (a : Fin ϱ) {v : SplitIndex ϱ μ → R} (hv : v (.inr (.inr a)) = 0) {β : R} (hβ : star β = -β)
    (w : SplitIndex ϱ μ → R) :
    ((floorHeisenbergElement hT hτ a hv hβ : GL (SplitIndex ϱ μ) R) :
        Matrix (SplitIndex ϱ μ) (SplitIndex ϱ μ) R) *ᵥ w =
      w + w (.inr (.inr a)) • v + ((β - τ * (star v ⬝ᵥ splitGram ϱ T *ᵥ v)) * w (.inr (.inr a)) -
        star v ⬝ᵥ splitGram ϱ T *ᵥ w) • Pi.single (.inl a) 1 := by
  rw [floorHeisenbergElement, unitaryGroupOf.val_siegelTransvection,
    siegelTransvection_single_inl_mulVec]

/-- Action of {name}`TauCeti.floorHeisenbergElement` on the basis vector $`e^*_a`. -/
theorem floorHeisenbergElement_mulVec_single_eStar (hT : T.IsHermitian) {τ : R}
    (hτ : τ + star τ = 1) (a : Fin ϱ) {v : SplitIndex ϱ μ → R} (hv : v (.inr (.inr a)) = 0)
    {β : R} (hβ : star β = -β) :
    ((floorHeisenbergElement hT hτ a hv hβ : GL (SplitIndex ϱ μ) R) :
        Matrix (SplitIndex ϱ μ) (SplitIndex ϱ μ) R) *ᵥ Pi.single (.inr (.inr a)) 1 =
      Pi.single (.inr (.inr a)) 1 + v +
        (β - τ * (star v ⬝ᵥ splitGram ϱ T *ᵥ v) - star (v (.inl a))) • Pi.single (.inl a) 1 := by
  rw [floorHeisenbergElement, unitaryGroupOf.val_siegelTransvection,
    siegelTransvection_single_inl_mulVec_single_eStar]

/-- Explicit matrix entries of {name}`TauCeti.floorHeisenbergElement`. -/
theorem floorHeisenbergElement_apply (hT : T.IsHermitian) {τ : R} (hτ : τ + star τ = 1)
    (a : Fin ϱ) {v : SplitIndex ϱ μ → R} (hv : v (.inr (.inr a)) = 0) {β : R} (hβ : star β = -β)
    (i j : SplitIndex ϱ μ) :
    ((floorHeisenbergElement hT hτ a hv hβ : GL (SplitIndex ϱ μ) R) :
        Matrix (SplitIndex ϱ μ) (SplitIndex ϱ μ) R) i j =
      (1 : Matrix (SplitIndex ϱ μ) (SplitIndex ϱ μ) R) i j + (if j = .inr (.inr a) then v i else 0)
        + (if i = .inl a then (if j = .inr (.inr a) then β - τ * (star v ⬝ᵥ splitGram ϱ T *ᵥ v)
          else 0) - star v ⬝ᵥ splitGram ϱ T *ᵥ Pi.single j 1 else 0) := by
  simpa only [mulVec_single_one, col_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Pi.single_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul,
    eq_comm (a := (Sum.inr (Sum.inr a) : SplitIndex ϱ μ)),
    eq_comm (a := (Sum.inl a : SplitIndex ϱ μ))] using
    congrFun (floorHeisenbergElement_mulVec hT hτ a hv hβ (Pi.single j 1)) i

/-- The floor Heisenberg element with $`v = 0` and $`\beta = 0` is the identity $`1`. -/
@[simp]
theorem floorHeisenbergElement_zero (hT : T.IsHermitian) {τ : R} (hτ : τ + star τ = 1)
    (a : Fin ϱ) :
    floorHeisenbergElement hT hτ a (v := 0) rfl (β := 0)
      (by simp only [star_zero, neg_zero]) = 1 := by
  ext i j
  simp [floorHeisenbergElement_apply]

/-- *The Heisenberg group law* on floor {lean}`a`:
$`\nu_a(v, \beta) \cdot \nu_a(v', \beta') = \nu_a(v + v', \beta + \beta' + \tau \cdot h(v', v) - \operatorname{star}(\tau \cdot h(v', v)))`.
-/
theorem floorHeisenbergElement_mul_floorHeisenbergElement (hT : T.IsHermitian) {τ : R}
    (hτ : τ + star τ = 1) (a : Fin ϱ) {v v' : SplitIndex ϱ μ → R}
    (hv : v (.inr (.inr a)) = 0) (hv' : v' (.inr (.inr a)) = 0)
    {β β' : R} (hβ : star β = -β) (hβ' : star β' = -β') :
    floorHeisenbergElement hT hτ a hv hβ * floorHeisenbergElement hT hτ a hv' hβ' =
      floorHeisenbergElement hT hτ a (v := v + v') (by simp only [Pi.add_apply, hv, hv', add_zero])
        (β := β + β' + (τ * (star v' ⬝ᵥ splitGram ϱ T *ᵥ v) -
          star (τ * (star v' ⬝ᵥ splitGram ϱ T *ᵥ v))))
        (by simp only [star_add, star_sub, star_star, hβ, hβ']; abel) := by
  have hmul := siegelTransvection_mul_siegelTransvection (Q := splitGram ϱ T) (σ := starRingEnd R)
    (ε := 1) (u := Pi.single (.inl a) 1) (w₁ := v) (w₂ := v')
    (by rw [starRingEnd_comp_eq_star, star_single_inl_dotProduct_splitGram_mulVec,
      Pi.single_eq_of_ne (by simp)])
    (by rw [starRingEnd_comp_eq_star, star_single_inl_dotProduct_splitGram_mulVec, hv'])
    (by rw [starRingEnd_comp_eq_star, ← (isHermitian_hyperbolicGram hT).star_dotProduct_mulVec_comm,
      star_single_inl_dotProduct_splitGram_mulVec, hv, star_zero])
    (β - τ * (star v ⬝ᵥ splitGram ϱ T *ᵥ v)) (β' - τ * (star v' ⬝ᵥ splitGram ϱ T *ᵥ v'))
  rw [starRingEnd_comp_eq_star] at hmul
  have hc : (β - τ * (star v ⬝ᵥ splitGram ϱ T *ᵥ v)) +
      (β' - τ * (star v' ⬝ᵥ splitGram ϱ T *ᵥ v')) - 1 * (star v ⬝ᵥ splitGram ϱ T *ᵥ v') =
      β + β' + (τ * (star v' ⬝ᵥ splitGram ϱ T *ᵥ v) -
        star (τ * (star v' ⬝ᵥ splitGram ϱ T *ᵥ v))) -
        τ * (star (v + v') ⬝ᵥ splitGram ϱ T *ᵥ (v + v')) := by
    simp only [star_add, add_dotProduct, mulVec_add, dotProduct_add, star_mul',
      (isHermitian_hyperbolicGram hT).star_dotProduct_mulVec_comm v' v]
    linear_combination (star v ⬝ᵥ splitGram ϱ T *ᵥ v') * hτ
  ext i j
  simpa only [floorHeisenbergElement, Subgroup.coe_mul, Units.val_mul,
    unitaryGroupOf.val_siegelTransvection, hc] using congrFun₂ hmul i j

/-- The inverse of $`\nu_a(v, \beta)` is
$`\nu_a(-v, -\beta + (\tau \cdot h(v, v) - \operatorname{star}(\tau \cdot h(v, v))))` (which
simplifies to $`\nu_a(-v, -\beta)` when {lean}`star τ = τ`). -/
theorem floorHeisenbergElement_inv (hT : T.IsHermitian) {τ : R} (hτ : τ + star τ = 1) (a : Fin ϱ)
    {v : SplitIndex ϱ μ → R} (hv : v (.inr (.inr a)) = 0) {β : R} (hβ : star β = -β) :
    (floorHeisenbergElement hT hτ a hv hβ)⁻¹ =
      floorHeisenbergElement hT hτ a (v := -v) (by simp only [Pi.neg_apply, hv, neg_zero])
        (β := -β + (τ * (star v ⬝ᵥ splitGram ϱ T *ᵥ v) -
          star (τ * (star v ⬝ᵥ splitGram ϱ T *ᵥ v))))
        (by simp only [star_add, star_neg, star_sub, star_star, hβ]; abel) := by
  refine inv_eq_of_mul_eq_one_right ?_
  rw [floorHeisenbergElement_mul_floorHeisenbergElement]
  convert floorHeisenbergElement_zero hT hτ a using 2
  · exact add_neg_cancel v
  · simp only [star_neg, neg_dotProduct, mul_neg, star_neg]
    abel

/-- *The parameters of a floor Heisenberg element are unique* when {lean}`v` and {lean}`v'` vanish
at $`e_a`: $`\nu_a(v, \beta) = \nu_a(v', \beta')` exactly when $`v = v'` and $`\beta = \beta'`. -/
@[simp]
theorem floorHeisenbergElement_inj (hT : T.IsHermitian) {τ : R} (hτ : τ + star τ = 1) (a : Fin ϱ)
    {v v' : SplitIndex ϱ μ → R} (hv : v (.inr (.inr a)) = 0) (hv' : v' (.inr (.inr a)) = 0)
    (hva : v (.inl a) = 0) (hva' : v' (.inl a) = 0) {β β' : R} (hβ : star β = -β)
    (hβ' : star β' = -β') :
    floorHeisenbergElement hT hτ a hv hβ = floorHeisenbergElement hT hτ a hv' hβ' ↔
      v = v' ∧ β = β' := by
  refine ⟨fun h ↦ ?_, fun ⟨hvv, hββ⟩ ↦ by subst hvv hββ; rfl⟩
  -- Compare the images of `e*_a`: `v` is their part off `e*_a` and `e_a`, and `β - τ h(v, v)`
  -- their entry at `e_a`.
  have he := floorHeisenbergElement_mulVec_single_eStar hT hτ a hv hβ
  rw [h, floorHeisenbergElement_mulVec_single_eStar, hva, hva', star_zero, sub_zero,
    sub_zero] at he
  obtain rfl : v = v' := by
    ext i
    by_cases hi : i = .inl a
    · rw [hi, hva, hva']
    · simpa [Pi.single_apply, hi] using (congrFun he i).symm
  have hea := congrFun he (.inl a)
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same,
    Pi.single_eq_of_ne (show (.inl a : SplitIndex ϱ μ) ≠ .inr (.inr a) by simp), hva, add_zero,
    zero_add, mul_one, sub_left_inj] at hea
  exact ⟨rfl, hea.symm⟩

/-- Conjugation of a floor Heisenberg element by an isometry {lean}`s` fixing $`e_a`:
$`s \cdot \nu_a(v, \beta) = \nu_a(s v, \beta) \cdot s`. -/
theorem _root_.Matrix.IsHermitian.mul_floorHeisenbergElement (hT : T.IsHermitian) {τ : R}
    (hτ : τ + star τ = 1) (a : Fin ϱ) {s : unitaryGroupOf (splitGram ϱ T)}
    (hs : ((s : GL (SplitIndex ϱ μ) R) : Matrix (SplitIndex ϱ μ) (SplitIndex ϱ μ) R) *ᵥ
      Pi.single (.inl a) 1 = Pi.single (.inl a) 1)
    {v : SplitIndex ϱ μ → R} (hv : v (.inr (.inr a)) = 0) {β : R} (hβ : star β = -β) :
    s * floorHeisenbergElement hT hτ a hv hβ =
      floorHeisenbergElement hT hτ a
        (v := ((s : GL (SplitIndex ϱ μ) R) : Matrix _ _ R) *ᵥ v)
        (by
          rw [← star_single_inl_dotProduct_splitGram_mulVec (T := T) (a := a)
            (w := ((s : GL (SplitIndex ϱ μ) R) : Matrix _ _ R) *ᵥ v), ← hs,
            mem_unitaryGroupOf_iff_forall_dotProduct.1 s.property,
            star_single_inl_dotProduct_splitGram_mulVec, hv]) hβ * s := by
  have hg : (((s : GL (SplitIndex ϱ μ) R) : Matrix _ _ R).map (starRingEnd R))ᵀ *
      splitGram ϱ T * ((s : GL (SplitIndex ϱ μ) R) : Matrix _ _ R) = splitGram ϱ T := by
    rw [transpose_map_starRingEnd, ← star_eq_conjTranspose]
    exact mem_unitaryGroupOf_iff.1 s.property
  have hnorm : star (((s : GL (SplitIndex ϱ μ) R) : Matrix _ _ R) *ᵥ v) ⬝ᵥ
      splitGram ϱ T *ᵥ (((s : GL (SplitIndex ϱ μ) R) : Matrix _ _ R) *ᵥ v) =
      star v ⬝ᵥ splitGram ϱ T *ᵥ v :=
    mem_unitaryGroupOf_iff_forall_dotProduct.1 s.property v v
  have hmul := mul_siegelTransvection (Q := splitGram ϱ T) (σ := starRingEnd R) (ε := 1)
    (u := Pi.single (.inl a) 1) hg v (β - τ * (star v ⬝ᵥ splitGram ϱ T *ᵥ v))
  rw [hs] at hmul
  ext i j
  simpa only [floorHeisenbergElement, Subgroup.coe_mul, Units.val_mul,
    unitaryGroupOf.val_siegelTransvection, hnorm] using congrFun₂ hmul i j

end SplitIndex

/-! ### The Siegel transformations $`S(e_a, v, c)` in $`\mathcal{N}_a` -/

section Siegel

variable {R : Type*} [CommRing R] [StarRing R] {ϱ : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
  {T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) R} {a : Fin ϱ}

/-- *The Siegel transformation $`S(e_a, v, c)` lies in $`\mathcal{N}_a`* for a vector {lean}`v`
vanishing on the floors below {lean}`a` (and at $`e^*_a`, as $`h(e_a, v) = v(e^*_a) = 0`). -/
theorem siegelTransvection_single_inl_mem_floorUnipotent (hJ : (splitGram ϱ T).IsHermitian)
    (hx : star (Pi.single (.inl a) 1 : BesselIndex ϱ κ → R) ⬝ᵥ
      splitGram ϱ T *ᵥ Pi.single (.inl a) 1 = 0) {v : BesselIndex ϱ κ → R}
    (hxv : star (Pi.single (.inl a) 1 : BesselIndex ϱ κ → R) ⬝ᵥ splitGram ϱ T *ᵥ v = 0) {c : R}
    (hc : c + star c + star v ⬝ᵥ splitGram ϱ T *ᵥ v = 0) (hv : ∀ i, besselFloor i < a → v i = 0) :
    unitaryGroupOf.siegelTransvection hJ hx hxv hc ∈ floorUnipotent ϱ T a := by
  have hva : v (.inr (.inr a)) = 0 := by rwa [star_single_inl_dotProduct_splitGram_mulVec] at hxv
  -- The entries of `v` at the `e*_b`, `b ≤ a`, vanish.
  have hv_le {b : Fin ϱ} (hb : b ≤ a) : v (.inr (.inr b)) = 0 :=
    (eq_or_lt_of_le hb).elim (by rintro rfl; exact hva) fun hb ↦ hv _ (by simpa using hb)
  -- The entries of `star v J` vanish on the floors at most `a`, except at `e*_a`.
  have hvJ {j : BesselIndex ϱ κ} (hj : besselFloor j ≤ a) (hja : j ≠ .inr (.inr a)) :
      (star v ᵥ* splitGram ϱ T) j = 0 := by
    rcases j with b | (k | ⟨⟩) | b
    · rw [vecMul_splitGram_apply_inl, Pi.star_apply, hv_le (by simpa using hj), star_zero]
    · simp at hj; omega
    · simp at hj; omega
    · have hb : b < a := lt_of_le_of_ne (by simpa using hj) fun h ↦ hja (by rw [h])
      rw [vecMul_splitGram_apply_eStar, Pi.star_apply, hv _ (by simpa using hb), star_zero]
  refine mem_floorUnipotent.2 ⟨(mem_floorFixingSubgroup ϱ T).2 fun i j hj ↦ ?_,
    mem_unipotentBelow.2 fun i j hij ↦ ?_⟩
  · have hj' : (.inr (.inr a) : BesselIndex ϱ κ) ≠ j := by rintro rfl; simp at hj
    rw [unitaryGroupOf.val_siegelTransvection, siegelTransvection_single_inl_apply,
      one_apply_ne hj', hvJ hj.le hj'.symm]
    ring
  · rw [unitaryGroupOf.val_siegelTransvection, siegelTransvection_single_inl_apply]
    by_cases hj : j = .inr (.inr a)
    · -- The column `e*_a` has level `2ϱ - a`, so the row `i` is some `e*_b` with `b ≤ a`.
      subst hj
      obtain ⟨b, rfl⟩ : ∃ b : Fin ϱ, i = .inr (.inr b) := by
        rcases i with b | (k | ⟨⟩) | b
        on_goal 4 => exact ⟨b, rfl⟩
        all_goals
          simp only [besselFloor_inl, besselFloor_x, besselFloor_z, besselFloor_eStar,
            splitLevel_inl, splitLevel_middle, splitLevel_eStar] at hij
          split_ifs at hij <;> omega
      have hb : b ≤ a := by
        simp only [besselFloor_eStar, splitLevel_eStar] at hij
        rw [Fin.le_iff_val_le_val]
        split_ifs at hij <;> omega
      rw [hv_le hb, one_apply_ne (by simp : (.inr (.inr b) : BesselIndex ϱ κ) ≠ .inl a)]
      ring
    · rw [one_apply_ne (Ne.symm hj)]
      by_cases hi : i = .inl a
      · -- The row `e_a` has level `a`, so the column `j` has floor at most `a`.
        subst hi
        have hj' : besselFloor j ≤ a := by
          rcases j with b | (k | ⟨⟩) | b <;>
            simp only [besselFloor_inl, besselFloor_x, besselFloor_z, besselFloor_eStar,
              splitLevel_inl, splitLevel_middle, splitLevel_eStar] at hij ⊢ <;>
            split_ifs at hij <;> omega
        rw [hvJ hj' hj]
        ring
      · rw [one_apply_ne hi]
        ring

/-- An isotropic vector {lean}`y` supported on the floors at least {lean}`a` with $`h(e_a, y) = 1`
is the image of $`e^*_a` under the Siegel transformation $`S(e_a, v, y(e_a))`, where $`v` is the
part of {lean}`y` on the floors above {lean}`a`, and
$`y(e_a) + \operatorname{star}(y(e_a)) + h(v, v) = 0`. -/
theorem exists_siegelTransvection_single_inl_mulVec_eStar_eq (hT : T.IsHermitian)
    {y : BesselIndex ϱ κ → R} (h₀ : ∀ j, besselFloor j < a → y j = 0)
    (h₁ : star (Pi.single (.inl a) 1 : BesselIndex ϱ κ → R) ⬝ᵥ splitGram ϱ T *ᵥ y = 1)
    (h₂ : star y ⬝ᵥ splitGram ϱ T *ᵥ y = 0) :
    ∃ v : BesselIndex ϱ κ → R, (∀ i, besselFloor i ≤ a → v i = 0) ∧
      y (.inl a) + star (y (.inl a)) + star v ⬝ᵥ splitGram ϱ T *ᵥ v = 0 ∧
      (splitGram ϱ T).siegelTransvection (starRingEnd R) 1 (Pi.single (.inl a) 1) v (y (.inl a)) *ᵥ
        Pi.single (.inr (.inr a)) 1 = y := by
  rw [star_single_inl_dotProduct_splitGram_mulVec] at h₁
  -- Write `y = x + v` with `x = e*_a + y(e_a) e_a` on the floor `a` and `v` on the floors above.
  set x : BesselIndex ϱ κ → R :=
    Pi.single (.inr (.inr a)) 1 + y (.inl a) • Pi.single (.inl a) 1 with hx_def
  have hx (i : BesselIndex ϱ κ) (hi : (a : ℕ) < besselFloor i) : x i = 0 := by
    have h₁ : i ≠ .inr (.inr a) := by rintro rfl; simp at hi
    have h₂ : i ≠ .inl a := by rintro rfl; simp at hi
    simp [x, h₁, h₂]
  have hv (i : BesselIndex ϱ κ) (hi : besselFloor i ≤ a) : (y - x) i = 0 := by
    rcases lt_or_eq_of_le hi with hi | hi
    · have h₁ : i ≠ .inr (.inr a) := by rintro rfl; simp at hi
      have h₂ : i ≠ .inl a := by rintro rfl; simp at hi
      simp [x, h₀ i hi, h₁, h₂]
    · rcases i with b | (k | ⟨⟩) | b
      · obtain rfl : b = a := Fin.ext (by simpa using hi)
        simp [x]
      · simp only [besselFloor_x] at hi
        omega
      · simp only [besselFloor_z] at hi
        omega
      · obtain rfl : b = a := Fin.ext (by simpa using hi)
        simp [x, h₁]
  set v := y - x
  have hy : y = x + v := (add_sub_cancel x y).symm
  clear_value v x
  -- Isotropy of `y` gives `y(e_a) + star y(e_a) + h(v, v) = 0`, as `v` is orthogonal to `x`.
  have hvx : star v ⬝ᵥ splitGram ϱ T *ᵥ x = 0 :=
    star_dotProduct_splitGram_mulVec_eq_zero_of_besselFloor T a.is_lt hv hx
  have hxv : star x ⬝ᵥ splitGram ϱ T *ᵥ v = 0 := by
    rw [← (isHermitian_hyperbolicGram hT).star_dotProduct_mulVec_comm, hvx, star_zero]
  have hxx : star x ⬝ᵥ splitGram ϱ T *ᵥ x = y (.inl a) + star (y (.inl a)) := by
    simp [hx_def, splitGram_mulVec_apply_inl, splitGram_mulVec_apply_eStar]
  refine ⟨v, hv, ?_, ?_⟩
  · rw [← h₂, ← hxx, hy]
    simp only [star_add, add_dotProduct, mulVec_add, dotProduct_add, hxv, hvx]
    ring
  · rw [siegelTransvection_single_inl_mulVec_single_eStar, hv _ (by simp), star_zero, sub_zero]
    conv_rhs => rw [hy, hx_def]
    module

end Siegel

section FloorUnipotent

variable {R κ : Type*} [CommRing R] [StarRing R] [Fintype κ] [DecidableEq κ]
  {ϱ : ℕ} {T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) R}

/-- A floor Heisenberg element of floor {lean}`a` lies in {lean}`TauCeti.floorUnipotent ϱ T a` when
{lean}`v` vanishes on floors $`< a` (as well as at $`e^*_a`). -/
theorem floorHeisenbergElement_mem_floorUnipotent (hT : T.IsHermitian) {τ : R}
    (hτ : τ + star τ = 1) (a : Fin ϱ) {v : BesselIndex ϱ κ → R} (hv : v (.inr (.inr a)) = 0)
    (hv_lt : ∀ i, besselFloor i < a → v i = 0) {β : R} (hβ : star β = -β) :
    floorHeisenbergElement hT hτ a hv hβ ∈ floorUnipotent ϱ T a :=
  siegelTransvection_single_inl_mem_floorUnipotent _ _ _ _ hv_lt

end FloorUnipotent

/-! ### $`\mathcal{N}_a` is the group of the Heisenberg elements -/

section Parametrisation

variable {R : Type*} [CommRing R] [StarRing R] {ϱ : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
  {T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) R} {τ : R} (hT : T.IsHermitian) (hτ : τ + star τ = 1)
  {a : Fin ϱ}

/-- An isotropic vector {lean}`y` supported on the floors at least {lean}`a` with $`h(e_a, y) = 1`
is the image of $`e^*_a` under a Heisenberg element $`\nu_a(v, \beta)`: $`v` is the part of
{lean}`y` on the floors above {lean}`a`, and $`\beta = y(e_a) + \tau h(v, v)`. -/
theorem exists_floorHeisenbergElement_mulVec_single_eStar_eq {y : BesselIndex ϱ κ → R}
    (h₀ : ∀ j, besselFloor j < a → y j = 0)
    (h₁ : star (Pi.single (.inl a) 1 : BesselIndex ϱ κ → R) ⬝ᵥ splitGram ϱ T *ᵥ y = 1)
    (h₂ : star y ⬝ᵥ splitGram ϱ T *ᵥ y = 0) :
    ∃ (v : BesselIndex ϱ κ → R) (hv : ∀ i, besselFloor i ≤ a → v i = 0) (β : R)
      (hβ : star β = -β),
      ((floorHeisenbergElement hT hτ a (hv _ (besselFloor_eStar a).le) hβ :
          GL (BesselIndex ϱ κ) R) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) *ᵥ
        Pi.single (.inr (.inr a)) 1 = y := by
  obtain ⟨v, hv, hiso, hy⟩ := exists_siegelTransvection_single_inl_mulVec_eStar_eq hT h₀ h₁ h₂
  have hvv := (isHermitian_hyperbolicGram (κ := Fin ϱ) hT).star_dotProduct_mulVec_comm v v
  refine ⟨v, hv, y (.inl a) + τ * (star v ⬝ᵥ splitGram ϱ T *ᵥ v), ?_, ?_⟩
  · rw [star_add, star_mul', hvv]
    linear_combination hiso + (star v ⬝ᵥ splitGram ϱ T *ᵥ v) * hτ
  · rwa [floorHeisenbergElement, unitaryGroupOf.val_siegelTransvection, add_sub_cancel_right]

include hT in
/-- *$`\mathcal{N}_a` is parametrised by the image of $`e^*_a`.* Let {lean}`T` be hermitian. For
$`a < \varrho`, the map $`u \mapsto u e^*_a` is a bijection from $`\mathcal{N}_a` onto the isotropic
vectors $`y` supported on the floors at least {lean}`a` with $`h(e_a, y) = 1`. -/
theorem bijOn_mulVec_eStar_floorUnipotent (a : Fin ϱ) :
    Set.BijOn (fun u : unitaryGroupOf (splitGram ϱ T) ↦
        ((u : GL (BesselIndex ϱ κ) R) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) *ᵥ
          Pi.single (.inr (.inr a)) 1)
      (floorUnipotent ϱ T a)
      {y | (∀ j, besselFloor j < a → y j = 0) ∧ star y ⬝ᵥ splitGram ϱ T *ᵥ y = 0 ∧
        star (Pi.single (.inl a) 1 : BesselIndex ϱ κ → R) ⬝ᵥ splitGram ϱ T *ᵥ y = 1} := by
  refine ⟨fun u hu ↦ ?_, fun u hu u' hu' huu' ↦ ?_, fun y ⟨h₀, h₂, h₁⟩ ↦ ?_⟩
  · obtain ⟨hH, hN⟩ := mem_floorUnipotent.1 hu
    exact mulVec_single_eStar_mem_of_mem_partialUnitriangularSubgroup_of_mem_floorFixingSubgroup
      (unipotentBelow_le_partialUnitriangularSubgroup _ _ hN) hH
  · -- `u⁻¹ u'` lies in `H_{a+1} ∩ 𝒩_{<a+1}`, which is trivial.
    dsimp only at huu'
    obtain ⟨hH', hN'⟩ := mem_floorUnipotent.1 hu'
    refine inv_mul_eq_one.1 (Subgroup.disjoint_def.1
      (disjoint_floorFixingSubgroup_unipotentBelow (a + 1))
      (inv_mul_mem_floorFixingSubgroup_succ
        (unipotentBelow_le_partialUnitriangularSubgroup _ _ hN') hH' hu huu')
      (mul_mem (inv_mem (mem_floorUnipotent.1 hu).2) hN'))
  · obtain ⟨v, hv, hc, hy⟩ := exists_siegelTransvection_single_inl_mulVec_eStar_eq hT h₀ h₁ h₂
    have hx : star (Pi.single (.inl a) 1 : BesselIndex ϱ κ → R) ⬝ᵥ
        splitGram ϱ T *ᵥ Pi.single (.inl a) 1 = 0 := by
      rw [star_single_inl_dotProduct_splitGram_mulVec]; simp
    have hxv : star (Pi.single (.inl a) 1 : BesselIndex ϱ κ → R) ⬝ᵥ splitGram ϱ T *ᵥ v = 0 := by
      rw [star_single_inl_dotProduct_splitGram_mulVec]; exact hv _ (besselFloor_eStar a).le
    exact ⟨_, siegelTransvection_single_inl_mem_floorUnipotent
      (isHermitian_hyperbolicGram hT) hx hxv hc fun i hi ↦ hv i hi.le,
      by dsimp only; rwa [unitaryGroupOf.val_siegelTransvection]⟩

/-- *$`\mathcal{N}_a` is the group of the Heisenberg elements of the floor {lean}`a`.* Let {lean}`T`
be hermitian and {lean}`τ + star τ = 1`. For $`a < \varrho`, an isometry lies in $`\mathcal{N}_a`
exactly when it is $`\nu_a(v, \beta)` for a vector $`v` supported on the floors above {lean}`a` and
some $`\beta` with {forward_lean}`star β = -β`. -/
theorem mem_floorUnipotent_iff_exists_eq_floorHeisenbergElement
    {u : unitaryGroupOf (splitGram ϱ T)} :
    u ∈ floorUnipotent ϱ T a ↔ ∃ (v : BesselIndex ϱ κ → R) (hv : ∀ i, besselFloor i ≤ a → v i = 0)
      (β : R) (hβ : star β = -β),
        u = floorHeisenbergElement hT hτ a (hv _ (besselFloor_eStar a).le) hβ := by
  refine ⟨fun hu ↦ ?_, ?_⟩
  · obtain ⟨h₀, h₂, h₁⟩ := (bijOn_mulVec_eStar_floorUnipotent hT a).mapsTo hu
    obtain ⟨v, hv, β, hβ, hy⟩ := exists_floorHeisenbergElement_mulVec_single_eStar_eq hT hτ h₀ h₁ h₂
    exact ⟨v, hv, β, hβ, (bijOn_mulVec_eStar_floorUnipotent hT a).injOn hu
      (floorHeisenbergElement_mem_floorUnipotent hT hτ a _ (fun i hi ↦ hv i hi.le) hβ) hy.symm⟩
  · rintro ⟨v, hv, β, hβ, rfl⟩
    exact floorHeisenbergElement_mem_floorUnipotent hT hτ a _ (fun i hi ↦ hv i hi.le) hβ

end Parametrisation

/-! ### The Weyl element of one floor and the change of variables
$`(c, n) \mapsto (w_a(c)^{-1} n)^{-1} e_a` -/

section FloorWeyl

variable {R : Type*} [CommRing R] [StarRing R] {ϱ : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
  {T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) R}

/-- *Floor coordinates of the isotropic vectors.* Let {lean}`T` be hermitian and $`a < \varrho`. The
map $`(c, u) \mapsto c (u e^*_a)` is a bijection from $`R^x \times \mathcal{N}_a` onto the isotropic
vectors $`y` supported on the floors at least {lean}`a` for which $`h(e_a, y)` is a unit; $`c` is
recovered as $`h(e_a, y)`. -/
theorem bijOn_smul_mulVec_eStar_floorUnipotent (hT : T.IsHermitian) (a : Fin ϱ) :
    Set.BijOn (fun x : Rˣ × unitaryGroupOf (splitGram ϱ T) ↦ (x.1 : R) •
        (((x.2 : GL (BesselIndex ϱ κ) R) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) *ᵥ
          Pi.single (.inr (.inr a)) 1))
      (Set.univ ×ˢ floorUnipotent ϱ T a)
      {y | (∀ j, besselFloor j < a → y j = 0) ∧ star y ⬝ᵥ splitGram ϱ T *ᵥ y = 0 ∧
        IsUnit (star (Pi.single (.inl a) 1 : BesselIndex ϱ κ → R) ⬝ᵥ splitGram ϱ T *ᵥ y)} := by
  have hB := bijOn_mulVec_eStar_floorUnipotent (T := T) hT a
  -- Scaling by a unit `c` multiplies `h(e_a, ·)` by `c` and keeps the other two conditions.
  have hpair (c : R) (y : BesselIndex ϱ κ → R) :
      star (Pi.single (.inl a) 1 : BesselIndex ϱ κ → R) ⬝ᵥ splitGram ϱ T *ᵥ (c • y) =
        c * (star (Pi.single (.inl a) 1 : BesselIndex ϱ κ → R) ⬝ᵥ splitGram ϱ T *ᵥ y) := by
    rw [mulVec_smul, dotProduct_smul, smul_eq_mul]
  have hiso (c : R) {y : BesselIndex ϱ κ → R} (hy : star y ⬝ᵥ splitGram ϱ T *ᵥ y = 0) :
      star (c • y) ⬝ᵥ splitGram ϱ T *ᵥ (c • y) = 0 := by
    rw [star_smul, mulVec_smul, dotProduct_smul, smul_dotProduct, hy, smul_zero, smul_zero]
  refine ⟨fun x hx ↦ ?_, fun x hx x' hx' hxx' ↦ ?_, fun y ⟨h₀, h₂, h₁⟩ ↦ ?_⟩
  · obtain ⟨h₀, h₂, h₁⟩ := hB.mapsTo hx.2
    exact ⟨fun j hj ↦ by dsimp only at h₀ ⊢; rw [Pi.smul_apply, h₀ j hj, smul_zero], hiso _ h₂,
      by rw [hpair, h₁, mul_one]; exact x.1.isUnit⟩
  · -- `h(e_a, ·)` recovers `c`, and then `u e*_a`, which determines `u`.
    dsimp only at hxx'
    have h := congrArg (fun y ↦
      star (Pi.single (.inl a) 1 : BesselIndex ϱ κ → R) ⬝ᵥ splitGram ϱ T *ᵥ y) hxx'
    rw [hpair, hpair, (hB.mapsTo hx.2).2.2, (hB.mapsTo hx'.2).2.2, mul_one, mul_one] at h
    have hc : x.1 = x'.1 := Units.ext h
    rw [hc] at hxx'
    exact Prod.ext hc (hB.injOn hx.2 hx'.2 (x'.1.isUnit.smul_left_cancel.1 hxx'))
  · -- Divide `y` by `c = h(e_a, y)` and parametrise the quotient by `𝒩_a`.
    set c := h₁.unit
    obtain ⟨u, hu, hyu⟩ := hB.surjOn (show ((c⁻¹ : Rˣ) : R) • y ∈ _ from
      ⟨fun j hj ↦ by rw [Pi.smul_apply, h₀ j hj, smul_zero], hiso _ h₂,
        by rw [hpair]; exact c.inv_mul⟩)
    refine ⟨(c, u), ⟨Set.mem_univ _, hu⟩, ?_⟩
    dsimp only at hyu ⊢
    rw [hyu, smul_smul, c.mul_inv, one_smul]

/-- *The floor change of variables.* Let {lean}`T` be hermitian and $`a < \varrho`. The map
$`(c, n) \mapsto (w_a(c)^{-1} n)^{-1} e_a = c (n^{-1} e^*_a)` is a bijection from
$`R^x \times \mathcal{N}_a` onto the isotropic vectors $`y` supported on the floors at least
{lean}`a` for which $`h(e_a, y)` is a unit. -/
theorem bijOn_inv_floorWeylElement_mul_inv_mulVec_single_inl (hT : T.IsHermitian) (a : Fin ϱ) :
    Set.BijOn (fun x : Rˣ × unitaryGroupOf (splitGram ϱ T) ↦
        ((((floorWeylElement T a x.1)⁻¹ * x.2)⁻¹ : unitaryGroupOf (splitGram ϱ T)) :
          GL (BesselIndex ϱ κ) R) *ᵥ (Pi.single (.inl a) 1 : BesselIndex ϱ κ → R))
      (Set.univ ×ˢ floorUnipotent ϱ T a)
      {y | (∀ j, besselFloor j < a → y j = 0) ∧ star y ⬝ᵥ splitGram ϱ T *ᵥ y = 0 ∧
        IsUnit (star (Pi.single (.inl a) 1 : BesselIndex ϱ κ → R) ⬝ᵥ splitGram ϱ T *ᵥ y)} := by
  -- `(c, n) ↦ (c, n⁻¹)` is a bijection of `Rˣ × 𝒩_a` onto itself.
  have hinv : Set.BijOn (fun x : Rˣ × unitaryGroupOf (splitGram ϱ T) ↦ (x.1, x.2⁻¹))
      (Set.univ ×ˢ floorUnipotent ϱ T a) (Set.univ ×ˢ floorUnipotent ϱ T a) :=
    ⟨fun x hx ↦ ⟨hx.1, inv_mem hx.2⟩, fun x _ x' _ h ↦ by simpa [Prod.ext_iff] using h,
      fun x hx ↦ ⟨(x.1, x.2⁻¹), ⟨hx.1, inv_mem hx.2⟩, by simp⟩⟩
  refine ((bijOn_smul_mulVec_eStar_floorUnipotent hT a).comp hinv).congr fun x _ ↦ ?_
  -- `(w⁻¹ n)⁻¹ e_a = n⁻¹ (w e_a) = n⁻¹ (c e*_a)`.
  symm
  dsimp only [Function.comp_apply]
  rw [_root_.mul_inv_rev, inv_inv, Subgroup.coe_mul, Units.val_mul, ← mulVec_mulVec,
    floorWeylElement_mulVec_single_inl, mulVec_smul]

end FloorWeyl

/-! ### Integrality of the elements of $`\mathcal{N}_a` -/

section Integrality

variable {R : Type*} [CommRing R] [StarRing R] {ϱ : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
  {T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) R} {𝒪 : Subring R}

/-- Let {lean}`𝒪` be a subring stable under {name}`star` such that the Gram matrix {name}`J` of the
split form has entries in {lean}`𝒪`, and let {lean}`T` be hermitian. An element {lean}`ν` of
$`\mathcal{N}_a` whose image $`\nu e^*_a` of $`e^*_a` has entries in {lean}`𝒪` lies in
$`K_{\mathcal{O}}(1)`. -/
theorem mem_besselCongruenceSubgroup_one_of_mem_floorUnipotent (hT : T.IsHermitian)
    (h𝒪 : ∀ x ∈ 𝒪, star x ∈ 𝒪) (hJ𝒪 : splitGram ϱ T ∈ 𝒪.matrix) {a : Fin ϱ}
    {ν : unitaryGroupOf (splitGram ϱ T)}
    (hν : ν ∈ floorUnipotent ϱ T a)
    (hy : ∀ i, (((ν : GL (BesselIndex ϱ κ) R) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) *ᵥ
      Pi.single (.inr (.inr a)) 1) i ∈ 𝒪) :
    ν ∈ besselCongruenceSubgroup ϱ T 𝒪 1 := by
  set y := ((ν : GL (BesselIndex ϱ κ) R) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) *ᵥ
    Pi.single (.inr (.inr a)) 1
  have h_single (k i : BesselIndex ϱ κ) : (Pi.single k 1 : BesselIndex ϱ κ → R) i ∈ 𝒪 := by
    rw [Pi.single_apply]
    split_ifs
    exacts [one_mem _, zero_mem _]
  have h_one (i k : BesselIndex ϱ κ) : (1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) i k ∈ 𝒪 :=
    by rw [Matrix.one_apply]; split_ifs; exacts [one_mem _, zero_mem _]
  -- `ν` is the Siegel transformation `S(e_a, v, y(e_a))` that sends `e*_a` to `y`
  have hmem : y ∈ _ := (bijOn_mulVec_eStar_floorUnipotent hT a).mapsTo hν
  obtain ⟨h₀, h₂, h₁⟩ := hmem
  obtain ⟨v, hv, hc, hSy⟩ := exists_siegelTransvection_single_inl_mulVec_eStar_eq hT h₀ h₁ h₂
  have hx : star (Pi.single (.inl a) 1 : BesselIndex ϱ κ → R) ⬝ᵥ
      splitGram ϱ T *ᵥ Pi.single (.inl a) 1 = 0 := by
    rw [star_single_inl_dotProduct_splitGram_mulVec]; simp
  have hxv : star (Pi.single (.inl a) 1 : BesselIndex ϱ κ → R) ⬝ᵥ splitGram ϱ T *ᵥ v = 0 := by
    rw [star_single_inl_dotProduct_splitGram_mulVec]; exact hv _ (besselFloor_eStar a).le
  have hνS : ν = unitaryGroupOf.siegelTransvection (isHermitian_hyperbolicGram hT) hx hxv hc :=
    (bijOn_mulVec_eStar_floorUnipotent hT a).injOn hν
      (siegelTransvection_single_inl_mem_floorUnipotent (isHermitian_hyperbolicGram hT) hx hxv hc
        fun i hi ↦ hv i hi.le)
      (by rw [unitaryGroupOf.val_siegelTransvection, hSy])
  -- `v = y - e*_a - y(e_a) e_a` has entries in `𝒪`
  have hv𝒪 (i : BesselIndex ϱ κ) : v i ∈ 𝒪 := by
    have h := congrFun hSy i
    rw [siegelTransvection_single_inl_mulVec_single_eStar, hv _ (by simp), star_zero,
      sub_zero] at h
    have h' : v i = y i - (Pi.single (.inr (.inr a)) 1 : BesselIndex ϱ κ → R) i -
        y (.inl a) * (Pi.single (.inl a) 1 : BesselIndex ϱ κ → R) i := by
      rw [← h]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [h']
    exact sub_mem (sub_mem (hy i) (h_single _ _)) (mul_mem (hy _) (h_single _ _))
  -- `S(e_a, w, c)` is integral for integral `w`, `c`; so are `ν` and `ν⁻¹ = S(e_a, -v, star c)`
  have hS (w : BesselIndex ϱ κ → R) (hw : ∀ i, w i ∈ 𝒪) {c : R} (hc : c ∈ 𝒪) :
      (splitGram ϱ T).siegelTransvection (starRingEnd R) 1 (Pi.single (.inl a) 1) w c ∈
        𝒪.matrix := by
    refine Subring.mem_matrix.2 fun i k ↦ ?_
    rw [siegelTransvection_single_inl_apply]
    have hwJ : (star w ᵥ* splitGram ϱ T) k ∈ 𝒪 :=
      sum_mem fun m _ ↦ mul_mem (h𝒪 _ (hw m)) (Subring.mem_matrix.1 hJ𝒪 m k)
    exact sub_mem (add_mem (h_one _ _)
      (mul_mem (h_one _ _) (add_mem (hw i) (mul_mem hc (h_one _ _))))) (mul_mem hwJ (h_one _ _))
  refine mem_besselCongruenceSubgroup_one.2 ⟨?_, ?_⟩
  · rw [hνS, unitaryGroupOf.val_siegelTransvection]
    exact hS v hv𝒪 (hy _)
  · rw [hνS, unitaryGroupOf.val_inv_siegelTransvection]
    exact hS (-v) (fun i ↦ neg_mem (hv𝒪 i)) (h𝒪 _ (hy _))

end Integrality

/-! ### The factorisation of $`\mathcal{N}_{<j}`, and the Bessel subgroup -/

section Factorisation

variable {R : Type*} [CommRing R] [StarRing R] {ϱ : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
  {T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) R} (hT : T.IsHermitian)

include hT in
/-- *Peeling off the floor {lean}`l`.* An element of $`Q_{l+1} \cap H_l` is $`\gamma \nu` with
$`\gamma \in H_{l+1}` and $`\nu \in \mathcal{N}_l`. -/
theorem exists_mem_floorFixingSubgroup_mul_mem_floorUnipotent {l : ℕ}
    {s : unitaryGroupOf (splitGram ϱ T)} (hQ : s ∈ partialUnitriangularSubgroup ϱ T (l + 1))
    (hH : s ∈ floorFixingSubgroup ϱ T l) :
    ∃ γ ∈ floorFixingSubgroup ϱ T (l + 1), ∃ ν ∈ floorUnipotent ϱ T l, s = γ * ν := by
  by_cases hl : l < ϱ
  swap
  · -- The floor `l` has no hyperbolic pair.
    exact ⟨s, mem_floorFixingSubgroup_succ hQ hH fun b hb ↦ absurd (hb ▸ b.is_lt) hl, 1,
      one_mem _, (mul_one s).symm⟩
  obtain ⟨a, rfl⟩ : ∃ a : Fin ϱ, (a : ℕ) = l := ⟨⟨l, hl⟩, rfl⟩
  have hQ' := inv_mem hQ
  have hH' := inv_mem hH
  -- The vector `s⁻¹ e*_a` is `ν e*_a` for some `ν ∈ 𝒩_a`; then `ν⁻¹ s⁻¹ ∈ H_{a+1}`.
  obtain ⟨ν, hν, hνs⟩ := (bijOn_mulVec_eStar_floorUnipotent hT a).surjOn
    (mulVec_single_eStar_mem_of_mem_partialUnitriangularSubgroup_of_mem_floorFixingSubgroup hQ' hH')
  refine ⟨s * ν, ?_, ν⁻¹, inv_mem hν, (mul_inv_cancel_right s ν).symm⟩
  rw [← Subgroup.inv_mem_iff, _root_.mul_inv_rev]
  exact inv_mul_mem_floorFixingSubgroup_succ hQ' hH' hν hνs

include hT in
/-- Every element of $`Q_j` is $`\gamma \nu` with $`\gamma \in H_j` and $`\nu \in \mathcal{N}_{<j}`.
-/
theorem exists_mem_floorFixingSubgroup_mul_mem_unipotentBelow {j : ℕ}
    {s : unitaryGroupOf (splitGram ϱ T)} (hs : s ∈ partialUnitriangularSubgroup ϱ T j) :
    ∃ γ ∈ floorFixingSubgroup ϱ T j, ∃ ν ∈ unipotentBelow ϱ T j, s = γ * ν := by
  induction j generalizing s with
  | zero => exact ⟨s, by simp, 1, one_mem _, (mul_one s).symm⟩
  | succ j ih =>
    obtain ⟨γ, hγ, ν, hν, rfl⟩ := ih (partialUnitriangularSubgroup_antitone j.le_succ hs)
    have hν' : ν ∈ unipotentBelow ϱ T (j + 1) := unipotentBelow_monotone j.le_succ hν
    have hγQ : γ ∈ partialUnitriangularSubgroup ϱ T (j + 1) :=
      (Subgroup.mul_mem_cancel_right _ (unipotentBelow_le_partialUnitriangularSubgroup _ _ hν)).1 hs
    obtain ⟨γ', hγ', μ, hμ, rfl⟩ :=
      exists_mem_floorFixingSubgroup_mul_mem_floorUnipotent hT hγQ hγ
    exact ⟨γ', hγ', μ * ν, mul_mem (mem_floorUnipotent.1 hμ).2 hν', mul_assoc _ _ _⟩

include hT in
/-- *$`\mathcal{N}_{<j} = \mathcal{N}_0 \cdots \mathcal{N}_{j-1}` with unique factors.* Let
{lean}`T` be hermitian. Every element {lean}`u` of $`\mathcal{N}_{<j}` is a product
$`u_0 u_1 \cdots u_{j-1}` with $`u_l \in \mathcal{N}_l`, and the factors are unique. -/
theorem existsUnique_prod_ofFn_of_mem_unipotentBelow {j : ℕ} {u : unitaryGroupOf (splitGram ϱ T)}
    (hu : u ∈ unipotentBelow ϱ T j) :
    ∃! x : Fin j → unitaryGroupOf (splitGram ϱ T),
      (∀ l : Fin j, x l ∈ floorUnipotent ϱ T l) ∧ u = (List.ofFn x).prod := by
  induction j generalizing u with
  | zero =>
    have h₁ : u = 1 := Subgroup.disjoint_def.1
      (disjoint_floorFixingSubgroup_unipotentBelow 0) (by simp) hu
    exact ⟨Fin.elim0, ⟨fun l ↦ l.elim0, by simp [h₁]⟩, fun x _ ↦ funext fun l ↦ l.elim0⟩
  | succ j ih =>
    -- Write `u⁻¹ = γ ν` with `γ ∈ H_j` and `ν ∈ 𝒩_{<j}`. As `H_j ∩ 𝒩_{<j}` is trivial, the last
    -- factor of `u = ν⁻¹ γ⁻¹` is `γ⁻¹` and the others are the factors of `ν⁻¹`.
    obtain ⟨γ, hγ, ν, hν, h_inv⟩ := exists_mem_floorFixingSubgroup_mul_mem_unipotentBelow hT
      (unipotentBelow_le_partialUnitriangularSubgroup _ _ (inv_mem hu))
    have h_eq : u = ν⁻¹ * γ⁻¹ := by rw [← _root_.mul_inv_rev, ← h_inv, inv_inv]
    have hγN : γ⁻¹ ∈ unipotentBelow ϱ T (j + 1) :=
      (Subgroup.mul_mem_cancel_left _ (inv_mem (unipotentBelow_monotone j.le_succ hν))).1
        (h_eq ▸ hu)
    obtain ⟨y, ⟨hy_mem, hy_prod⟩, hy_unique⟩ := ih (inv_mem hν)
    refine ⟨Fin.snoc y γ⁻¹, ⟨fun l ↦ ?_, ?_⟩, fun x ⟨hx_mem, hx_prod⟩ ↦ ?_⟩
    · cases l using Fin.lastCases with
      | last =>
        rw [Fin.snoc_last]
        exact mem_floorUnipotent.2 ⟨inv_mem hγ, hγN⟩
      | cast l =>
        rw [Fin.snoc_castSucc]
        exact hy_mem l
    · rw [List.ofFn_succ', List.prod_concat]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      rw [h_eq, hy_prod]
    · rw [List.ofFn_succ', List.prod_concat] at hx_prod
      -- Both factorisations of `u` are through `𝒩_{<j}` and `H_j`, which intersect trivially.
      have h := ((Subgroup.mul_injective_of_disjoint
        (disjoint_floorFixingSubgroup_unipotentBelow j).symm).eq_iff
          (a := (⟨_, prod_ofFn_mem_unipotentBelow fun l : Fin j ↦ hx_mem l.castSucc⟩,
            ⟨_, (mem_floorUnipotent.1 (hx_mem (Fin.last j))).1⟩))
          (b := (⟨_, inv_mem hν⟩, ⟨_, inv_mem hγ⟩))).1 (hx_prod.symm.trans h_eq)
      simp only [Prod.mk.injEq, Subtype.mk.injEq] at h
      -- `Fin.init x l` is `x l.castSucc` by definition.
      have h_init : Fin.init x = y := hy_unique _ ⟨fun l ↦ hx_mem l.castSucc, h.1.symm⟩
      rw [← h_init, ← h.2, Fin.snoc_init_self]

include hT in
/-- *$`U = \mathcal{N}_0 \cdots \mathcal{N}_{\varrho-1}` with unique factors.* -/
theorem existsUnique_prod_ofFn_of_mem_besselU {u : unitaryGroupOf (splitGram ϱ T)}
    (hu : u ∈ besselU ϱ T) :
    ∃! x : Fin ϱ → unitaryGroupOf (splitGram ϱ T),
      (∀ l : Fin ϱ, x l ∈ floorUnipotent ϱ T l) ∧ u = (List.ofFn x).prod :=
  existsUnique_prod_ofFn_of_mem_unipotentBelow hT ((unipotentBelow_eq_besselU le_rfl).ge hu)

include hT in
/-- *$`S = U H`.* Let {lean}`T` be hermitian. The Bessel subgroup $`S` consists of the products
$`u h` with $`u \in U` and $`h \in H`. -/
theorem mem_besselS_iff_exists_mul {s : unitaryGroupOf (splitGram ϱ T)} :
    s ∈ besselS ϱ T ↔ ∃ u ∈ besselU ϱ T, ∃ h ∈ besselH ϱ T, s = u * h := by
  refine ⟨fun hs ↦ ?_, ?_⟩
  · -- `s = h ν = (h ν h⁻¹) h`, and `H ⊆ S` normalises `U`.
    obtain ⟨h, hh, ν, hν, rfl⟩ := exists_mem_floorFixingSubgroup_mul_mem_unipotentBelow hT hs
    have hνU : ν ∈ besselU ϱ T := unipotentBelow_le_besselU _ hν
    exact ⟨h * ν * h⁻¹, conj_mem_besselU_of_mem_besselS (besselH_le_besselS hh) hνU, h, hh,
      (inv_mul_cancel_right (h * ν) h).symm⟩
  · rintro ⟨u, hu, h, hh, rfl⟩
    exact mul_mem (besselU_le_partialUnitriangularSubgroup _ hu) (besselH_le_besselS hh)

end Factorisation

end TauCeti
