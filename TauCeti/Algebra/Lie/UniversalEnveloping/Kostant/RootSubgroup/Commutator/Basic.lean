/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.UniversalEnveloping.Commutator.Basic
public import TauCeti.Algebra.Lie.UniversalEnveloping.Kostant.RootSubgroup.Basic
import TauCeti.Algebra.Lie.UniversalEnveloping.Commutator.DoublyLaced
import scripts.DocRoles

set_option doc.verso true

/-!
# Chevalley commutator relations for Kostant root subgroups

Let $`U_{\mathbb{Z}} = \operatorname{kostantForm}(e, h)` act on a rational vector space $`V` through
$`\rho`, let $`M \le V` be a $`U_{\mathbb{Z}}`-stable additive subgroup, and let $`e_i`, $`e_j`,
$`e_k` be distinguished root vectors with nilpotent images. If

```
⁅eᵢ, eⱼ⁆ = c • eₖ,   ⁅eᵢ, eₖ⁆ = 0,   ⁅eⱼ, eₖ⁆ = 0
```

for an integer $`c` — the situation of two roots $`\alpha`, $`\beta` with $`\alpha + \beta` a root
but neither $`2\alpha + \beta` nor $`\alpha + 2\beta` a root, $`c` being the Chevalley structure
constant $`N_{\alpha \beta}` — then the root subgroups on the points of $`M \otimes A` satisfy the
Chevalley commutator relation

```
x_α(t) x_β(u) x_α(t)⁻¹ = x_β(u) x_{α+β}(c t u).
```

This is the case of the Chevalley commutator formula in which only one further root subgroup
occurs; in a simply-laced root system every pair of non-proportional roots falls under it or under
the commuting case. The relation holds over every commutative ring $`A`, with no factorial
inverted, because it descends from the coefficient-one normal-ordering rule for divided powers.

The multiply-laced types $`B`, $`C`, and $`F_4` also produce pairs $`\alpha`, $`\beta` for which
$`2\alpha + \beta` is a root. There the second bracket no longer vanishes: instead

```
⁅eᵢ, eⱼ⁆ = c • eₖ,   ⁅eᵢ, ⁅eᵢ, eⱼ⁆⁆ = (2 * d) • e_l,   ⁅eᵢ, e_l⁆ = ⁅eⱼ, eₖ⁆ = 0,
```

the factor $`2` being what makes $`(ad e_i)^2 e_j / 2` integral, and the relation acquires one more
factor:

```
x_α(t) x_β(u) x_α(t)⁻¹ = x_β(u) x_{α+β}(c t u) x_{2α+β}(d t² u).
```

Type $`G_2` additionally needs the longer chain with factors at $`3\alpha + \beta` and
$`3\alpha + 2\beta`; its transport to Kostant root subgroups is in
{module -checked}`TauCeti.Algebra.Lie.UniversalEnveloping.Kostant.RootSubgroup.Commutator.G2.Basic`.

The Lie-bracket exponential identities are supplied by
{name}`TauCeti.UniversalEnvelopingAlgebra.baseChangeExp_mul_baseChangeExp_of_lie_eq` and
{name}`TauCeti.UniversalEnvelopingAlgebra.baseChangeExp_mul_baseChangeExp_of_lie_lie_eq`; this file
transports them to {forward}`TauCeti.UniversalEnvelopingAlgebra.kostantRootSubgroupPoints` in
{name}`LinearMap.GeneralLinearGroup`.

## Main results

* {forward}`TauCeti.UniversalEnvelopingAlgebra.commute_kostantRootSubgroupPoints`: root subgroups of
  commuting root vectors commute.
* {forward}`TauCeti.UniversalEnvelopingAlgebra.kostantRootSubgroupPoints_mul_of_lie_eq`: the
  Chevalley commutator relation, for any $`\mathbb{G}_a`-point carrying the parameter
  $`c \cdot t \cdot u`.
* {forward}`TauCeti.UniversalEnvelopingAlgebra.kostantRootSubgroupPoints_mul_of_lie_eq'`: the same
  relation with that point written out.
* {forward}`TauCeti.UniversalEnvelopingAlgebra.kostantRootSubgroupPoints_conj_of_lie_eq`: its
  conjugation form.
* {forward}`TauCeti.UniversalEnvelopingAlgebra.kostantRootSubgroupPoints_conj_of_lie_eq'`: the
  conjugation form with that point written out.
* {forward}`TauCeti.UniversalEnvelopingAlgebra.commutatorElement_kostantRootSubgroupPoints_of_lie_eq`:
  the element-commutator form.
* {forward}`TauCeti.UniversalEnvelopingAlgebra.commutatorElement_kostantRootSubgroupPoints_of_lie_eq'`:
  the element-commutator form with the third point written out.
* {forward}`TauCeti.UniversalEnvelopingAlgebra.kostantRootSubgroupPoints_mul_of_lie_lie_eq`: the
  Chevalley commutator relation for the chain $`\beta`, $`\alpha + \beta`, $`2\alpha + \beta`, for
  $`\mathbb{G}_a`-points carrying the parameters $`c \cdot t \cdot u` and $`d \cdot t^2 \cdot u`.
* {forward}`TauCeti.UniversalEnvelopingAlgebra.kostantRootSubgroupPoints_mul_of_lie_lie_eq'`: the
  same relation with those points written out.
* {forward}`TauCeti.UniversalEnvelopingAlgebra.kostantRootSubgroupPoints_conj_of_lie_lie_eq`: its
  conjugation form.
* {forward}`TauCeti.UniversalEnvelopingAlgebra.kostantRootSubgroupPoints_conj_of_lie_lie_eq'`: the
  conjugation form with those points written out.

## References

* J. E. Humphreys, _Introduction to Lie Algebras and Representation Theory_, §§26--27.
* R. W. Carter, _Simple Groups of Lie Type_, Theorem 5.2.2.
* J. C. Jantzen, _Representations of Algebraic Groups_, II.1.
-/

public section

open TensorProduct WithConv
open scoped commutatorElement

namespace TauCeti.UniversalEnvelopingAlgebra

universe u v w

variable {L : Type u} [LieRing L] [LieAlgebra ℚ L]
variable {ι : Type w} {κ : Type*}
variable {V : Type v} [AddCommGroup V] [Module ℚ V]

variable (e : ι → L) (h : κ → L)
variable (ρ : _root_.UniversalEnvelopingAlgebra ℚ L →ₐ[ℚ] Module.End ℚ V)
variable (M : AddSubgroup V)
variable (hM : ∀ u ∈ kostantForm e h, ∀ v ∈ M, ρ u v ∈ M)

-- Match tensor products to the `ℤ`-algebra instance stored by `CommAlgCat` objects.
attribute [local instance high] Algebra.toModule

/-- A Kostant-stable lattice is stable under the divided powers of every integral multiple of a
distinguished root vector. -/
theorem dividedPower_zsmul_apply_mem (e : ι → L) (h : κ → L)
    (ρ : _root_.UniversalEnvelopingAlgebra ℚ L →ₐ[ℚ] Module.End ℚ V) (M : AddSubgroup V)
    (hM : ∀ u ∈ kostantForm e h, ∀ v ∈ M, ρ u v ∈ M) (c : ℤ) (k : ι) : ∀ n, ∀ v ∈ M,
    Associative.dividedPower n (c • ρ (_root_.UniversalEnvelopingAlgebra.ι ℚ (e k))) • v ∈ M := by
  exact fun n => Associative.dividedPower_zsmul_smul_mem c _ M
    (fun _ hv => dividedPower_apply_mem_of_kostantForm_apply_mem e h ρ hM k n hv)

variable {A : Type*} [CommRing A] [Algebra ℤ A]

/-- *The degenerate Chevalley commutator relation for Kostant root subgroups.* Root subgroups
attached to commuting root vectors commute. For a root system this is the case of two roots whose
sum is not a root and which are not opposite. -/
theorem commute_kostantRootSubgroupPoints {i j : ι} (hij : ⁅e i, e j⁆ = 0)
    (hi : IsNilpotent (ρ (_root_.UniversalEnvelopingAlgebra.ι ℚ (e i))))
    (hj : IsNilpotent (ρ (_root_.UniversalEnvelopingAlgebra.ι ℚ (e j))))
    (f g : WithConv (SymmetricAlgebra ℤ ℤ →ₐ[ℤ] A)) :
    Commute (kostantRootSubgroupPoints e h ρ M hM i hi f)
      (kostantRootSubgroupPoints e h ρ M hM j hj g) := by
  refine Units.ext ?_
  simp only [Units.val_mul, kostantRootSubgroupPoints_val]
  exact commute_baseChangeExp_of_lie_eq_zero ρ M hij _ _ _ _

/-- *The Chevalley commutator relation for Kostant root subgroups.* Suppose the distinguished root
vectors satisfy $`[e_i, e_j] = c \cdot e_k` with $`e_k` central for both, and let {lean}`w` be any
$`\mathbb{G}_a`-point whose parameter is {lean}`c` times the product of the parameters of {lean}`f`
and {lean}`g`. Then

```
xᵢ(f) xⱼ(g) = xⱼ(g) xₖ(w) xᵢ(f).
```

The hypotheses are exactly the class-two case of the Chevalley commutator formula: $`\alpha + \beta`
is a root, while $`2\alpha + \beta` and $`\alpha + 2\beta` are not. -/
theorem kostantRootSubgroupPoints_mul_of_lie_eq {i j k : ι} {c : ℤ}
    (hij : ⁅e i, e j⁆ = c • e k) (hik : ⁅e i, e k⁆ = 0) (hjk : ⁅e j, e k⁆ = 0)
    (hi : IsNilpotent (ρ (_root_.UniversalEnvelopingAlgebra.ι ℚ (e i))))
    (hj : IsNilpotent (ρ (_root_.UniversalEnvelopingAlgebra.ι ℚ (e j))))
    (hk : IsNilpotent (ρ (_root_.UniversalEnvelopingAlgebra.ι ℚ (e k))))
    (f g w : WithConv (SymmetricAlgebra ℤ ℤ →ₐ[ℤ] A))
    (hw : Multiplicative.toAdd (AdditiveGroup.gaPointsMulEquiv (R := ℤ) (A := A) w) =
      (c : A) * (Multiplicative.toAdd (AdditiveGroup.gaPointsMulEquiv (R := ℤ) (A := A) f) *
        Multiplicative.toAdd (AdditiveGroup.gaPointsMulEquiv (R := ℤ) (A := A) g))) :
    kostantRootSubgroupPoints e h ρ M hM i hi f *
        kostantRootSubgroupPoints e h ρ M hM j hj g =
      kostantRootSubgroupPoints e h ρ M hM j hj g *
        kostantRootSubgroupPoints e h ρ M hM k hk w *
        kostantRootSubgroupPoints e h ρ M hM i hi f := by
  refine Units.ext ?_
  simp only [Units.val_mul, kostantRootSubgroupPoints_val]
  rw [hw]
  exact baseChangeExp_mul_baseChangeExp_of_lie_eq ρ M hij hik hjk (fun _ => hk) _ _ _ _ _

/-- The Chevalley commutator relation with the third $`\mathbb{G}_a`-point written out: it is the
point whose parameter is {lean}`c` times the product of the parameters of {lean}`f` and {lean}`g`.
-/
theorem kostantRootSubgroupPoints_mul_of_lie_eq' {i j k : ι} {c : ℤ}
    (hij : ⁅e i, e j⁆ = c • e k) (hik : ⁅e i, e k⁆ = 0) (hjk : ⁅e j, e k⁆ = 0)
    (hi : IsNilpotent (ρ (_root_.UniversalEnvelopingAlgebra.ι ℚ (e i))))
    (hj : IsNilpotent (ρ (_root_.UniversalEnvelopingAlgebra.ι ℚ (e j))))
    (hk : IsNilpotent (ρ (_root_.UniversalEnvelopingAlgebra.ι ℚ (e k))))
    (f g : WithConv (SymmetricAlgebra ℤ ℤ →ₐ[ℤ] A)) :
    kostantRootSubgroupPoints e h ρ M hM i hi f *
        kostantRootSubgroupPoints e h ρ M hM j hj g =
      kostantRootSubgroupPoints e h ρ M hM j hj g *
        kostantRootSubgroupPoints e h ρ M hM k hk
          ((AdditiveGroup.gaPointsMulEquiv (R := ℤ) (A := A)).symm
            (Multiplicative.ofAdd ((c : A) *
              (Multiplicative.toAdd (AdditiveGroup.gaPointsMulEquiv (R := ℤ) (A := A) f) *
                Multiplicative.toAdd (AdditiveGroup.gaPointsMulEquiv (R := ℤ) (A := A) g))))) *
        kostantRootSubgroupPoints e h ρ M hM i hi f :=
  kostantRootSubgroupPoints_mul_of_lie_eq e h ρ M hM hij hik hjk hi hj hk f g _
    (congrArg Multiplicative.toAdd
      ((AdditiveGroup.gaPointsMulEquiv (R := ℤ) (A := A)).apply_symm_apply _))

/-- The conjugation form of the Chevalley commutator relation: conjugating the root subgroup of
$`e_j` by the root subgroup of $`e_i` multiplies it by the root subgroup of $`e_k`, at the parameter
$`c \cdot t \cdot u`. -/
theorem kostantRootSubgroupPoints_conj_of_lie_eq {i j k : ι} {c : ℤ}
    (hij : ⁅e i, e j⁆ = c • e k) (hik : ⁅e i, e k⁆ = 0) (hjk : ⁅e j, e k⁆ = 0)
    (hi : IsNilpotent (ρ (_root_.UniversalEnvelopingAlgebra.ι ℚ (e i))))
    (hj : IsNilpotent (ρ (_root_.UniversalEnvelopingAlgebra.ι ℚ (e j))))
    (hk : IsNilpotent (ρ (_root_.UniversalEnvelopingAlgebra.ι ℚ (e k))))
    (f g w : WithConv (SymmetricAlgebra ℤ ℤ →ₐ[ℤ] A))
    (hw : Multiplicative.toAdd (AdditiveGroup.gaPointsMulEquiv (R := ℤ) (A := A) w) =
      (c : A) * (Multiplicative.toAdd (AdditiveGroup.gaPointsMulEquiv (R := ℤ) (A := A) f) *
        Multiplicative.toAdd (AdditiveGroup.gaPointsMulEquiv (R := ℤ) (A := A) g))) :
    kostantRootSubgroupPoints e h ρ M hM i hi f *
        kostantRootSubgroupPoints e h ρ M hM j hj g *
        (kostantRootSubgroupPoints e h ρ M hM i hi f)⁻¹ =
      kostantRootSubgroupPoints e h ρ M hM j hj g *
        kostantRootSubgroupPoints e h ρ M hM k hk w := by
  rw [kostantRootSubgroupPoints_mul_of_lie_eq e h ρ M hM hij hik hjk hi hj hk f g w hw,
    mul_inv_cancel_right]

/-- The conjugation form of the Chevalley commutator relation with the third $`\mathbb{G}_a`-point
written out: it is the point whose parameter is {lean}`c` times the product of the parameters of
{lean}`f` and {lean}`g`. -/
theorem kostantRootSubgroupPoints_conj_of_lie_eq' {i j k : ι} {c : ℤ}
    (hij : ⁅e i, e j⁆ = c • e k) (hik : ⁅e i, e k⁆ = 0) (hjk : ⁅e j, e k⁆ = 0)
    (hi : IsNilpotent (ρ (_root_.UniversalEnvelopingAlgebra.ι ℚ (e i))))
    (hj : IsNilpotent (ρ (_root_.UniversalEnvelopingAlgebra.ι ℚ (e j))))
    (hk : IsNilpotent (ρ (_root_.UniversalEnvelopingAlgebra.ι ℚ (e k))))
    (f g : WithConv (SymmetricAlgebra ℤ ℤ →ₐ[ℤ] A)) :
    kostantRootSubgroupPoints e h ρ M hM i hi f *
        kostantRootSubgroupPoints e h ρ M hM j hj g *
        (kostantRootSubgroupPoints e h ρ M hM i hi f)⁻¹ =
      kostantRootSubgroupPoints e h ρ M hM j hj g *
        kostantRootSubgroupPoints e h ρ M hM k hk
          ((AdditiveGroup.gaPointsMulEquiv (R := ℤ) (A := A)).symm
            (Multiplicative.ofAdd ((c : A) *
              (Multiplicative.toAdd (AdditiveGroup.gaPointsMulEquiv (R := ℤ) (A := A) f) *
                Multiplicative.toAdd (AdditiveGroup.gaPointsMulEquiv (R := ℤ) (A := A) g))))) :=
  kostantRootSubgroupPoints_conj_of_lie_eq e h ρ M hM hij hik hjk hi hj hk f g _
    (congrArg Multiplicative.toAdd
      ((AdditiveGroup.gaPointsMulEquiv (R := ℤ) (A := A)).apply_symm_apply _))

/-- *The canonical class-two Chevalley commutator relation for Kostant root-subgroup actions.*
Suppose $`[e_i, e_j] = c \cdot e_k`, with $`e_k` commuting with $`e_i` and $`e_j`, and let {lean}`z`
have additive parameter {lean}`c` times the product of the parameters of {lean}`f` and {lean}`g`.
Then $`[x_i(f), x_j(g)] = x_k(z)`. -/
theorem commutatorElement_kostantRootSubgroupPoints_of_lie_eq {i j k : ι} {c : ℤ}
    (hij : ⁅e i, e j⁆ = c • e k) (hik : ⁅e i, e k⁆ = 0) (hjk : ⁅e j, e k⁆ = 0)
    (hi : IsNilpotent (ρ (_root_.UniversalEnvelopingAlgebra.ι ℚ (e i))))
    (hj : IsNilpotent (ρ (_root_.UniversalEnvelopingAlgebra.ι ℚ (e j))))
    (hk : IsNilpotent (ρ (_root_.UniversalEnvelopingAlgebra.ι ℚ (e k))))
    (f g z : WithConv (SymmetricAlgebra ℤ ℤ →ₐ[ℤ] A))
    (hz : Multiplicative.toAdd (AdditiveGroup.gaPointsMulEquiv (R := ℤ) (A := A) z) =
      (c : A) * (Multiplicative.toAdd (AdditiveGroup.gaPointsMulEquiv (R := ℤ) (A := A) f) *
        Multiplicative.toAdd (AdditiveGroup.gaPointsMulEquiv (R := ℤ) (A := A) g))) :
    ⁅kostantRootSubgroupPoints e h ρ M hM i hi f,
        kostantRootSubgroupPoints e h ρ M hM j hj g⁆ =
      kostantRootSubgroupPoints e h ρ M hM k hk z := by
  rw [commutatorElement_def,
    kostantRootSubgroupPoints_conj_of_lie_eq e h ρ M hM hij hik hjk hi hj hk f g z hz]
  rw [(commute_kostantRootSubgroupPoints e h ρ M hM hjk hj hk g z).eq]
  simp

/-- The canonical class-two Chevalley commutator relation with the third $`\mathbb{G}_a`-point
written out at parameter {lean}`c` times the product of the parameters of {lean}`f` and {lean}`g`.
-/
theorem commutatorElement_kostantRootSubgroupPoints_of_lie_eq' {i j k : ι} {c : ℤ}
    (hij : ⁅e i, e j⁆ = c • e k) (hik : ⁅e i, e k⁆ = 0) (hjk : ⁅e j, e k⁆ = 0)
    (hi : IsNilpotent (ρ (_root_.UniversalEnvelopingAlgebra.ι ℚ (e i))))
    (hj : IsNilpotent (ρ (_root_.UniversalEnvelopingAlgebra.ι ℚ (e j))))
    (hk : IsNilpotent (ρ (_root_.UniversalEnvelopingAlgebra.ι ℚ (e k))))
    (f g : WithConv (SymmetricAlgebra ℤ ℤ →ₐ[ℤ] A)) :
    ⁅kostantRootSubgroupPoints e h ρ M hM i hi f,
        kostantRootSubgroupPoints e h ρ M hM j hj g⁆ =
      kostantRootSubgroupPoints e h ρ M hM k hk
        ((AdditiveGroup.gaPointsMulEquiv (R := ℤ) (A := A)).symm
          (Multiplicative.ofAdd ((c : A) *
            (Multiplicative.toAdd (AdditiveGroup.gaPointsMulEquiv (R := ℤ) (A := A) f) *
              Multiplicative.toAdd (AdditiveGroup.gaPointsMulEquiv (R := ℤ) (A := A) g))))) :=
  commutatorElement_kostantRootSubgroupPoints_of_lie_eq
    e h ρ M hM hij hik hjk hi hj hk f g _
      (congrArg Multiplicative.toAdd
        ((AdditiveGroup.gaPointsMulEquiv (R := ℤ) (A := A)).apply_symm_apply _))

/-- *The Chevalley commutator relation for Kostant root subgroups along the chain
$`\beta`, $`\alpha + \beta`, $`2\alpha + \beta`.* Suppose the distinguished root vectors satisfy

```
⁅eᵢ, eⱼ⁆ = c • eₖ,   ⁅eᵢ, ⁅eᵢ, eⱼ⁆⁆ = (2 * d) • e_l,
```

with $`[e_i, e_l] = [e_j, e_k] = 0`, and let {lean}`p`, {lean}`q` be $`\mathbb{G}_a`-points whose
parameters are $`c t u` and $`d t^2 u`, where $`t` and $`u` are the parameters of {lean}`f` and
{lean}`g`. Then

```
xᵢ(f) xⱼ(g) = xⱼ(g) xₖ(p) x_l(q) xᵢ(f).
```

These hypotheses are the case of the Chevalley commutator formula in which the roots
$`i \alpha + j \beta` with $`i, j > 0` are exactly $`\alpha + \beta` and $`2 \alpha + \beta`; the
factor $`2` in the second bracket records that the integral element of the Kostant form is
$`(ad e_i)^2 e_j / 2`. -/
theorem kostantRootSubgroupPoints_mul_of_lie_lie_eq {i j k l : ι} {c d : ℤ}
    (hij : ⁅e i, e j⁆ = c • e k) (hiij : ⁅e i, ⁅e i, e j⁆⁆ = (2 * d) • e l)
    (hil : ⁅e i, e l⁆ = 0) (hjk : ⁅e j, e k⁆ = 0)
    (hi : IsNilpotent (ρ (_root_.UniversalEnvelopingAlgebra.ι ℚ (e i))))
    (hj : IsNilpotent (ρ (_root_.UniversalEnvelopingAlgebra.ι ℚ (e j))))
    (hk : IsNilpotent (ρ (_root_.UniversalEnvelopingAlgebra.ι ℚ (e k))))
    (hl : IsNilpotent (ρ (_root_.UniversalEnvelopingAlgebra.ι ℚ (e l))))
    (f g p q : WithConv (SymmetricAlgebra ℤ ℤ →ₐ[ℤ] A))
    (hp : Multiplicative.toAdd (AdditiveGroup.gaPointsMulEquiv (R := ℤ) (A := A) p) =
      (c : A) * (Multiplicative.toAdd (AdditiveGroup.gaPointsMulEquiv (R := ℤ) (A := A) f) *
        Multiplicative.toAdd (AdditiveGroup.gaPointsMulEquiv (R := ℤ) (A := A) g)))
    (hq : Multiplicative.toAdd (AdditiveGroup.gaPointsMulEquiv (R := ℤ) (A := A) q) =
      (d : A) * (Multiplicative.toAdd (AdditiveGroup.gaPointsMulEquiv (R := ℤ) (A := A) f) ^ 2 *
        Multiplicative.toAdd (AdditiveGroup.gaPointsMulEquiv (R := ℤ) (A := A) g))) :
    kostantRootSubgroupPoints e h ρ M hM i hi f *
        kostantRootSubgroupPoints e h ρ M hM j hj g =
      kostantRootSubgroupPoints e h ρ M hM j hj g *
        kostantRootSubgroupPoints e h ρ M hM k hk p *
        kostantRootSubgroupPoints e h ρ M hM l hl q *
        kostantRootSubgroupPoints e h ρ M hM i hi f := by
  refine Units.ext ?_
  simp only [Units.val_mul, kostantRootSubgroupPoints_val]
  rw [hp, hq]
  exact baseChangeExp_mul_baseChangeExp_of_lie_lie_eq ρ M hij hiij hil hjk hk hl
    _ _ _ _ _ _

/-- The Chevalley commutator relation for the chain $`\beta`, $`\alpha + \beta`, $`2\alpha + \beta`,
with the two extra $`\mathbb{G}_a`-points written out: their parameters are $`c t u` and $`d t^2 u`.
-/
theorem kostantRootSubgroupPoints_mul_of_lie_lie_eq' {i j k l : ι} {c d : ℤ}
    (hij : ⁅e i, e j⁆ = c • e k) (hiij : ⁅e i, ⁅e i, e j⁆⁆ = (2 * d) • e l)
    (hil : ⁅e i, e l⁆ = 0) (hjk : ⁅e j, e k⁆ = 0)
    (hi : IsNilpotent (ρ (_root_.UniversalEnvelopingAlgebra.ι ℚ (e i))))
    (hj : IsNilpotent (ρ (_root_.UniversalEnvelopingAlgebra.ι ℚ (e j))))
    (hk : IsNilpotent (ρ (_root_.UniversalEnvelopingAlgebra.ι ℚ (e k))))
    (hl : IsNilpotent (ρ (_root_.UniversalEnvelopingAlgebra.ι ℚ (e l))))
    (f g : WithConv (SymmetricAlgebra ℤ ℤ →ₐ[ℤ] A)) :
    kostantRootSubgroupPoints e h ρ M hM i hi f *
        kostantRootSubgroupPoints e h ρ M hM j hj g =
      kostantRootSubgroupPoints e h ρ M hM j hj g *
        kostantRootSubgroupPoints e h ρ M hM k hk
          ((AdditiveGroup.gaPointsMulEquiv (R := ℤ) (A := A)).symm
            (Multiplicative.ofAdd ((c : A) *
              (Multiplicative.toAdd (AdditiveGroup.gaPointsMulEquiv (R := ℤ) (A := A) f) *
                Multiplicative.toAdd (AdditiveGroup.gaPointsMulEquiv (R := ℤ) (A := A) g))))) *
        kostantRootSubgroupPoints e h ρ M hM l hl
          ((AdditiveGroup.gaPointsMulEquiv (R := ℤ) (A := A)).symm
            (Multiplicative.ofAdd ((d : A) *
              (Multiplicative.toAdd (AdditiveGroup.gaPointsMulEquiv (R := ℤ) (A := A) f) ^ 2 *
                Multiplicative.toAdd (AdditiveGroup.gaPointsMulEquiv (R := ℤ) (A := A) g))))) *
        kostantRootSubgroupPoints e h ρ M hM i hi f :=
  kostantRootSubgroupPoints_mul_of_lie_lie_eq e h ρ M hM hij hiij hil hjk hi hj hk hl f g _ _
    (congrArg Multiplicative.toAdd
      ((AdditiveGroup.gaPointsMulEquiv (R := ℤ) (A := A)).apply_symm_apply _))
    (congrArg Multiplicative.toAdd
      ((AdditiveGroup.gaPointsMulEquiv (R := ℤ) (A := A)).apply_symm_apply _))

/-- The conjugation form of the Chevalley commutator relation for the chain $`\beta`,
$`\alpha + \beta`, $`2\alpha + \beta`: conjugating the root subgroup of $`e_j` by that of $`e_i`
multiplies it by the root subgroups of $`e_k` and of $`e_l`, at the parameters $`c t u` and
$`d t^2 u`. -/
theorem kostantRootSubgroupPoints_conj_of_lie_lie_eq {i j k l : ι} {c d : ℤ}
    (hij : ⁅e i, e j⁆ = c • e k) (hiij : ⁅e i, ⁅e i, e j⁆⁆ = (2 * d) • e l)
    (hil : ⁅e i, e l⁆ = 0) (hjk : ⁅e j, e k⁆ = 0)
    (hi : IsNilpotent (ρ (_root_.UniversalEnvelopingAlgebra.ι ℚ (e i))))
    (hj : IsNilpotent (ρ (_root_.UniversalEnvelopingAlgebra.ι ℚ (e j))))
    (hk : IsNilpotent (ρ (_root_.UniversalEnvelopingAlgebra.ι ℚ (e k))))
    (hl : IsNilpotent (ρ (_root_.UniversalEnvelopingAlgebra.ι ℚ (e l))))
    (f g p q : WithConv (SymmetricAlgebra ℤ ℤ →ₐ[ℤ] A))
    (hp : Multiplicative.toAdd (AdditiveGroup.gaPointsMulEquiv (R := ℤ) (A := A) p) =
      (c : A) * (Multiplicative.toAdd (AdditiveGroup.gaPointsMulEquiv (R := ℤ) (A := A) f) *
        Multiplicative.toAdd (AdditiveGroup.gaPointsMulEquiv (R := ℤ) (A := A) g)))
    (hq : Multiplicative.toAdd (AdditiveGroup.gaPointsMulEquiv (R := ℤ) (A := A) q) =
      (d : A) * (Multiplicative.toAdd (AdditiveGroup.gaPointsMulEquiv (R := ℤ) (A := A) f) ^ 2 *
        Multiplicative.toAdd (AdditiveGroup.gaPointsMulEquiv (R := ℤ) (A := A) g))) :
    kostantRootSubgroupPoints e h ρ M hM i hi f *
        kostantRootSubgroupPoints e h ρ M hM j hj g *
        (kostantRootSubgroupPoints e h ρ M hM i hi f)⁻¹ =
      kostantRootSubgroupPoints e h ρ M hM j hj g *
        kostantRootSubgroupPoints e h ρ M hM k hk p *
        kostantRootSubgroupPoints e h ρ M hM l hl q := by
  rw [kostantRootSubgroupPoints_mul_of_lie_lie_eq e h ρ M hM hij hiij hil hjk hi hj hk hl
    f g p q hp hq, mul_inv_cancel_right]

/-- The conjugation form of the Chevalley commutator relation for the chain
$`\beta`, $`\alpha + \beta`, $`2\alpha + \beta`,
with the two extra $`\mathbb{G}_a`-points written out. -/
theorem kostantRootSubgroupPoints_conj_of_lie_lie_eq' {i j k l : ι} {c d : ℤ}
    (hij : ⁅e i, e j⁆ = c • e k) (hiij : ⁅e i, ⁅e i, e j⁆⁆ = (2 * d) • e l)
    (hil : ⁅e i, e l⁆ = 0) (hjk : ⁅e j, e k⁆ = 0)
    (hi : IsNilpotent (ρ (_root_.UniversalEnvelopingAlgebra.ι ℚ (e i))))
    (hj : IsNilpotent (ρ (_root_.UniversalEnvelopingAlgebra.ι ℚ (e j))))
    (hk : IsNilpotent (ρ (_root_.UniversalEnvelopingAlgebra.ι ℚ (e k))))
    (hl : IsNilpotent (ρ (_root_.UniversalEnvelopingAlgebra.ι ℚ (e l))))
    (f g : WithConv (SymmetricAlgebra ℤ ℤ →ₐ[ℤ] A)) :
    kostantRootSubgroupPoints e h ρ M hM i hi f *
        kostantRootSubgroupPoints e h ρ M hM j hj g *
        (kostantRootSubgroupPoints e h ρ M hM i hi f)⁻¹ =
      kostantRootSubgroupPoints e h ρ M hM j hj g *
        kostantRootSubgroupPoints e h ρ M hM k hk
          ((AdditiveGroup.gaPointsMulEquiv (R := ℤ) (A := A)).symm
            (Multiplicative.ofAdd ((c : A) *
              (Multiplicative.toAdd (AdditiveGroup.gaPointsMulEquiv (R := ℤ) (A := A) f) *
                Multiplicative.toAdd (AdditiveGroup.gaPointsMulEquiv (R := ℤ) (A := A) g))))) *
        kostantRootSubgroupPoints e h ρ M hM l hl
          ((AdditiveGroup.gaPointsMulEquiv (R := ℤ) (A := A)).symm
            (Multiplicative.ofAdd ((d : A) *
              (Multiplicative.toAdd (AdditiveGroup.gaPointsMulEquiv (R := ℤ) (A := A) f) ^ 2 *
                Multiplicative.toAdd (AdditiveGroup.gaPointsMulEquiv (R := ℤ) (A := A) g))))) :=
  kostantRootSubgroupPoints_conj_of_lie_lie_eq e h ρ M hM hij hiij hil hjk hi hj hk hl f g _ _
    (congrArg Multiplicative.toAdd
      ((AdditiveGroup.gaPointsMulEquiv (R := ℤ) (A := A)).apply_symm_apply _))
    (congrArg Multiplicative.toAdd
      ((AdditiveGroup.gaPointsMulEquiv (R := ℤ) (A := A)).apply_symm_apply _))

end TauCeti.UniversalEnvelopingAlgebra
