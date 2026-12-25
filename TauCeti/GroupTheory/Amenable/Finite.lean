/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.TypeTags.Finite
public import Mathlib.Algebra.Order.BigOperators.Expect
public import TauCeti.GroupTheory.Amenable.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Finite averages; finite groups are amenable

For a finite nonempty subset $`F` of a topological group $`G`, averaging over $`F`,

```
m_F f = 𝔼 x ∈ F, f x = |F|⁻¹ ∑_{x ∈ F} f x,
```

is a mean on {name}`TauCeti.UCB` $`G`. On a finite group, the average over the whole group,

```
m f = 𝔼 x, f x = (∑ x, f x) / |G|,
```

is the uniform mean. It is left invariant because $`x \mapsto g^{-1} \cdot x` permutes $`G`, so
every finite topological group is amenable, whatever its topology. The additive counterparts
({forward}`TauCeti.AddMean.average`, {forward}`TauCeti.AddMean.uniform`,
{forward}`TauCeti.AddAmenable.of_finite`) follow by
{name (full := Mathlib.Tactic.ToAdditive.to_additive)}`to_additive` and type-tag transport.

Conversely, the uniform mean is the only left-invariant mean on a finite group: the sum
$`\sum_g L_g f` of the left translates of $`f` is the constant function $`\sum_x f(x)`
({name}`TauCeti.UCB.sum_leftTranslation`), so a left-invariant mean $`m` satisfies
$`|G| \cdot m(f) = \sum_x f(x)`. In particular, on a group with one element the uniform
mean is evaluation at that element.

## Main definitions

* {forward}`TauCeti.Mean.average` applied to $`F` and hF, {forward}`TauCeti.AddMean.average` applied
  to $`F` and hF: the average over a finite nonempty set $`F`, as a mean.
* {forward}`TauCeti.Mean.uniform` $`G`, {forward}`TauCeti.AddMean.uniform` $`A`: the normalized
  counting mean $`f \mapsto \mathbb{E} x, f x` on a finite group.

## Main results

* {forward}`TauCeti.Mean.average_singleton`, {forward}`TauCeti.AddMean.average_singleton`: the
  average over a singleton is point evaluation.
* {forward}`TauCeti.Mean.average_univ`, {forward}`TauCeti.AddMean.average_univ`: the average over
  the whole of a finite group is the uniform mean.
* {forward}`TauCeti.Mean.uniform_apply`, {forward}`TauCeti.Mean.uniform_apply_eq_sum_div_card`: the
  value of the uniform mean, for any choice of {name}`Fintype` instance.
* {forward}`TauCeti.Mean.isLeftInvariant_uniform`,
  {forward}`TauCeti.AddMean.isLeftInvariant_uniform`: the uniform mean is left invariant.
* {forward}`TauCeti.Mean.isLeftInvariant_iff_eq_uniform`,
  {forward}`TauCeti.AddMean.isLeftInvariant_iff_eq_uniform`: it is the unique left-invariant mean.
* {forward}`TauCeti.AddMean.equivMultiplicative_uniform`,
  {forward}`TauCeti.Mean.equivAdditive_uniform`: compatibility of the uniform mean with type-tag
  equivalences.
* {forward}`TauCeti.Amenable.of_finite`, {forward}`TauCeti.AddAmenable.of_finite`: finite
  topological groups are amenable.

## References

* A. Garrido, _An introduction to amenable groups_, §1.
* B. Bekka, P. de la Harpe, A. Valette, _Kazhdan's Property (T)_, Appendix G.1.
-/

public section

noncomputable section

open scoped BoundedContinuousFunction BigOperators

namespace TauCeti

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

namespace Mean

/-- The average $`f \mapsto \mathbb{E} x \in F, f x` over a finite nonempty set $`F \subseteq G`, as
a mean on {lean}`UCB G`. -/
@[to_additive
  /-- The average `f ↦ 𝔼 x ∈ F, f x` over a finite nonempty set `F ⊆ G`, as an additive mean
  on `AddUCB G`. -/]
def average (F : Finset G) (hF : F.Nonempty) : Mean G :=
  mk₀
    { toFun f := 𝔼 x ∈ F, (f : G →ᵇ ℝ) x
      map_add' f f' := by simp [Finset.expect_add_distrib]
      map_smul' c f := by simp [Finset.mul_expect] }
    (fun f hf => Finset.expect_nonneg fun x _ => UCB.le_def.1 hf x)
    (by simp [hF])

section Average

variable {F : Finset G} (hF : F.Nonempty)

@[to_additive (attr := simp)]
theorem average_apply (f : UCB G) : average F hF f = 𝔼 x ∈ F, (f : G →ᵇ ℝ) x :=
  mk₀_apply _ _ _ f

/-- The average over {lean}`F` is the sum over {lean}`F` divided by the cardinality of {lean}`F`. -/
@[to_additive average_apply_eq_sum_div_card
  /-- The average over `F` is the sum over `F` divided by the cardinality of `F`. -/]
theorem average_apply_eq_sum_div_card (f : UCB G) :
    average F hF f = (∑ x ∈ F, (f : G →ᵇ ℝ) x) / F.card := by
  rw [average_apply, Finset.expect_eq_sum_div_card]

/-- The average over a singleton {lean}`({x} : Finset G)` is evaluation at {lean}`x`. -/
@[to_additive (attr := simp)
  /-- The average over a singleton `{x}` is evaluation at `x`. -/]
theorem average_singleton (x : G) : average {x} (Finset.singleton_nonempty x) = eval G x :=
  ext fun f => by simp

end Average

section Uniform

variable [Finite G]

variable (G) in
/-- The normalized counting mean $`f \mapsto \mathbb{E} x, f x` on a finite topological group
{lean}`G`. -/
@[to_additive
  /-- The normalized counting mean `f ↦ 𝔼 x, f x` on a finite additive topological group `G`. -/]
def uniform : Mean G :=
  letI := Fintype.ofFinite G
  average Finset.univ Finset.univ_nonempty

/-- The uniform mean is the average over the group. The {name}`Fintype` instance is arbitrary. -/
@[to_additive (attr := simp)
  /-- The uniform mean is the average over the additive group. The `Fintype` instance is
  arbitrary. -/]
theorem uniform_apply [Fintype G] (f : UCB G) : uniform G f = 𝔼 x, (f : G →ᵇ ℝ) x := by
  simp only [uniform, average_apply]
  congr!

/-- On a finite group, the average over the whole group is the uniform mean. -/
@[to_additive (attr := simp)
  /-- On a finite additive group, the average over the whole group is the uniform mean. -/]
theorem average_univ [Fintype G] : average Finset.univ Finset.univ_nonempty = uniform G :=
  ext fun f => by simp

/-- The uniform mean is the sum over the group divided by its cardinality. The {name}`Fintype`
instance is arbitrary. -/
@[to_additive uniform_apply_eq_sum_div_card
  /-- The uniform mean is the sum over the additive group divided by its cardinality. The `Fintype`
  instance is arbitrary. -/]
theorem uniform_apply_eq_sum_div_card [Fintype G] (f : UCB G) :
    uniform G f = (∑ x, (f : G →ᵇ ℝ) x) / Fintype.card G := by
  rw [uniform_apply, Fintype.expect_eq_sum_div_card]

end Uniform

end Mean

namespace AddMean

section Uniform

variable {A : Type*} [AddGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A] [Finite A]

/-- The uniform mean on a finite additive group is left invariant, since left addition permutes
the additive group. -/
theorem isLeftInvariant_uniform : (uniform A).IsLeftInvariant := by
  have := Fintype.ofFinite A
  refine isLeftInvariant_iff.2 fun a f => ?_
  simp only [uniform_apply, AddUCB.leftTranslation_apply]
  exact Fintype.expect_equiv (Equiv.addLeft (-a)) _ _ fun _ => rfl

/-- A left-invariant additive mean on a finite additive group is the uniform mean. -/
theorem IsLeftInvariant.eq_uniform {m : AddMean A} (hm : m.IsLeftInvariant) : m = uniform A := by
  have := Fintype.ofFinite A
  refine ext fun f => ?_
  have h := congr(m $(AddUCB.sum_leftTranslation f))
  simp only [map_sum, hm.apply_leftTranslation, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, map_algebraMap] at h
  rw [uniform_apply_eq_sum_div_card, ← h, mul_div_cancel_left₀]
  exact Nat.cast_ne_zero.2 Fintype.card_ne_zero

end Uniform

end AddMean

namespace Mean

section Uniform

variable [Finite G]

/-- The uniform mean is left invariant, since left multiplication permutes the group. -/
@[to_additive existing]
theorem isLeftInvariant_uniform : (uniform G).IsLeftInvariant := by
  have := Fintype.ofFinite G
  refine isLeftInvariant_iff.2 fun g f => ?_
  simp only [uniform_apply, UCB.leftTranslation_apply]
  exact Fintype.expect_equiv (Equiv.mulLeft g⁻¹) _ _ fun _ => rfl

/-- A left-invariant mean on a finite group is the uniform mean. -/
@[to_additive existing]
theorem IsLeftInvariant.eq_uniform {m : Mean G} (hm : m.IsLeftInvariant) : m = uniform G := by
  have := Fintype.ofFinite G
  refine ext fun f => ?_
  have h := congr(m $(UCB.sum_leftTranslation f))
  simp only [map_sum, hm.apply_leftTranslation, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, map_algebraMap] at h
  rw [uniform_apply_eq_sum_div_card, ← h, mul_div_cancel_left₀]
  exact Nat.cast_ne_zero.2 Fintype.card_ne_zero

/-- On a finite group, the uniform mean is the unique left-invariant mean. -/
@[to_additive
  /-- On a finite additive group, the uniform mean is the unique left-invariant mean. -/]
theorem isLeftInvariant_iff_eq_uniform {m : Mean G} : m.IsLeftInvariant ↔ m = uniform G :=
  ⟨IsLeftInvariant.eq_uniform, fun h => h ▸ isLeftInvariant_uniform⟩

end Uniform

/-- On a group with one element, the uniform mean is evaluation at that element. -/
@[to_additive
  /-- On an additive group with one element, the uniform mean is evaluation at that element. -/]
theorem uniform_eq_eval [Subsingleton G] (x : G) : uniform G = eval G x :=
  ext fun f => by
    have : Unique G := uniqueOfSubsingleton x
    rw [uniform_apply, Fintype.expect_eq_sum_div_card]
    simp [Unique.eq_default x]

end Mean

section TypeTags

variable {A : Type*} [AddGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A] [Finite A]

/-- {name}`AddMean.equivMultiplicative` carries {lean}`AddMean.uniform A` to
{lean}`Mean.uniform (Multiplicative A)`. -/
@[simp]
theorem AddMean.equivMultiplicative_uniform :
    equivMultiplicative (uniform A) = Mean.uniform (Multiplicative A) :=
  (isLeftInvariant_equivMultiplicative_iff.2 isLeftInvariant_uniform).eq_uniform

/-- {lean}`(AddMean.equivMultiplicative (A := A)).symm` carries
{lean}`Mean.uniform (Multiplicative A)` to {lean}`AddMean.uniform A`. -/
@[simp]
theorem AddMean.equivMultiplicative_symm_uniform :
    equivMultiplicative.symm (Mean.uniform (Multiplicative A)) = uniform A :=
  (equivMultiplicative (A := A)).symm_apply_eq.2 equivMultiplicative_uniform.symm

/-- {name}`Mean.equivAdditive` sends {lean}`Mean.uniform G` to {lean}`AddMean.uniform (Additive G)`.
-/
@[simp]
theorem Mean.equivAdditive_uniform [Finite G] :
    equivAdditive (uniform G) = AddMean.uniform (Additive G) :=
  (isLeftInvariant_equivAdditive_iff.2 isLeftInvariant_uniform).eq_uniform

/-- {lean}`(Mean.equivAdditive (G := G)).symm` sends {lean}`AddMean.uniform (Additive G)` to
{lean}`Mean.uniform G`.
-/
@[simp]
theorem Mean.equivAdditive_symm_uniform [Finite G] :
    equivAdditive.symm (AddMean.uniform (Additive G)) = uniform G :=
  (equivAdditive (G := G)).symm_apply_eq.2 equivAdditive_uniform.symm

end TypeTags

/-- A finite topological group is amenable, for any group topology. -/
instance (priority := 100) Amenable.of_finite [Finite G] : Amenable G :=
  ⟨⟨Mean.uniform G, Mean.isLeftInvariant_uniform⟩⟩

/-- A finite additive topological group is amenable, for any additive-group topology. -/
instance (priority := 100) AddAmenable.of_finite {A : Type*} [AddGroup A] [TopologicalSpace A]
    [IsTopologicalAddGroup A] [Finite A] : AddAmenable A :=
  ⟨inferInstance⟩

attribute [to_additive existing] Amenable.of_finite

end TauCeti
