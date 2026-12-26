/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.Coinduced.Discrete
public import TauCeti.RepresentationTheory.Homological.ContCohomology.ExplicitFunctoriality
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Homogeneous
import scripts.DocRoles

set_option doc.verso true

/-!
# Shapiro's lemma in degrees zero, one and two

For a profinite group $`G`, a *closed* subgroup $`U` and a discrete $`U`-module $`A`, the coinduced
module $`\operatorname{Coind}_U^G A` of {name}`TauCeti.DiscreteCoind` computes the cohomology of
$`U`:

```
H⁰(G, Coind_U^G A) ≅ H⁰(U, A),   H¹(G, Coind_U^G A) ≅ H¹(U, A),
H²(G, Coind_U^G A) ≅ H²(U, A).
```

All three isomorphisms are _evaluation at $`1`_ composed with restriction to $`U`, so in degrees one
and two the forward map is the compatible-pair pullback {name}`TauCeti.ContCohomology.explicitMap1`,
respectively {forward_lean (ns := TauCeti.ContCohomology)}`explicitMap2`, along the pair consisting
of the inclusion $`U \hookrightarrow G` and the counit {name}`TauCeti.DiscreteCoind.eval`; nothing
about it depends on a choice. The choice enters only in proving that this map is bijective, and what
it uses is a continuous section of $`G \to G / U`
({name}`TauCeti.exists_continuous_rightCosetFactorization`, Ribes-Zalesskii Prop. 2.2.2): writing
$`g = w(g) \cdot r(g)` with $`w : G \to U` continuous and $`w(u \cdot g) = u \cdot w(g)`, a
continuous $`1`-cocycle $`c` of $`U` is spread over $`G` as

```
(a g) x = c (w (x * g)) - c (w x),
```

which is {forward}`TauCeti.ContCohomology.coindCochain1`. This is a continuous $`1`-cocycle of $`G`
with values in $`\operatorname{Coind}_U^G A` whose Shapiro image is $`c` up to the explicit
coboundary $`d^0 (c (w 1))` ({forward}`TauCeti.ContCohomology.shapiroCocycles1_coindCocycle1`), and
conversely every continuous $`1`-cocycle $`f` of $`G` differs from the cochain rebuilt from its
Shapiro image by an explicit coboundary
({forward}`TauCeti.ContCohomology.sub_coindCochain1_mem_B1`). Those two identities make the forward
map bijective, and because the isomorphism is pinned by its forward direction the section formula
for the inverse ({forward}`TauCeti.ContCohomology.explicitShapiro1_symm_apply`) holds for _every_
such factorization, so there is no separate independence statement to prove.

Degree two is the same argument written in the homogeneous form of
{module}`TauCeti.RepresentationTheory.Homological.ContCohomology.Homogeneous`, which is what makes
it manageable: {forward}`TauCeti.ContCohomology.coindCochain2` sends a continuous $`2`-cocycle $`c`
of $`U` to

```
(a (g, h)) y = homogeneous2 c (w y) (w (y * g)) (w (y * g * h)),
```

the homogeneous form of $`c` read at the three points $`y`, $`y g`, $`y g h` of $`G` pushed into
$`U` by $`w`. Its cocycle identity is the four-term homogeneous relation
{name}`TauCeti.ContCohomology.homogeneous2_add_eq_add`, and the comparison of a cocycle with the
cochain rebuilt from its Shapiro image is the pointwise prism identity
{name}`TauCeti.ContCohomology.homogeneous2_sub_comp` applied along $`w`. Here the factorization is
required to be *normalized*, $`w(1) = 1`, which
{name}`TauCeti.exists_continuous_rightCosetFactorization` supplies: the Shapiro image of the rebuilt
cochain is then $`c` on the nose ({forward}`TauCeti.ContCohomology.shapiroCocycles2_coindCocycle2`),
where a factorization with $`w(1) = s` would return the conjugate of $`c` by $`s` instead.
Continuity of both cochains, and of the primitives of the coboundaries, in their group arguments
follows from joint continuity in the group arguments and the point of $`G`, because $`G` is compact
({name}`Continuous.of_uncurry_coe`).

## Main definitions

* {forward}`TauCeti.ContCohomology.constCoind` and
  {forward}`TauCeti.ContCohomology.explicitShapiro0`: the constant coinduced element at a
  $`U`-invariant coefficient, and $`H^0(G, \operatorname{Coind}_U^G A) \simeq_{+} H^0(U, A)`.
* {forward}`TauCeti.ContCohomology.shapiroCocycles1` and
  {forward}`TauCeti.ContCohomology.explicitShapiroMap1`: the forward Shapiro map on continuous
  $`1`-cocycles and on $`H^1`.
* {forward}`TauCeti.ContCohomology.shapiroLift`, {forward}`TauCeti.ContCohomology.coindCochain1` and
  {forward}`TauCeti.ContCohomology.coindCocycle1`: the inverse cochain built from a continuous
  right-coset factorization.
* {forward}`TauCeti.ContCohomology.explicitShapiro1`:
  $`H^1(G, \operatorname{Coind}_U^G A) \simeq_{+} H^1(U, A)`.
* {forward}`TauCeti.ContCohomology.shapiroCocycles2` and
  {forward}`TauCeti.ContCohomology.explicitShapiroMap2`: the forward Shapiro map on continuous
  $`2`-cocycles and on $`H^2`.
* {forward}`TauCeti.ContCohomology.coindCochain2` and
  {forward}`TauCeti.ContCohomology.coindCocycle2`: the inverse cochain in degree two, built from a
  normalized continuous right-coset factorization.
* {forward}`TauCeti.ContCohomology.explicitShapiro2`:
  $`H^2(G, \operatorname{Coind}_U^G A) \simeq_{+} H^2(U, A)`.

## Implementation notes

Degree zero needs only separately continuous multiplication on $`G`: a $`G`-invariant element of the
coinduced module is constant, and the constant it takes is $`U`-invariant. Degrees one and two are
where profiniteness and closedness of $`U` are used, through the continuous factorization; for an
_open_ $`U` the finite transversal {name}`Quotient.out` would already suffice, but openness is not
assumed anywhere here.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, _Cohomology of Number Fields_, 2nd ed., (1.6.4). Note the
  terminology trap flagged in the footnote on p. 61: NSW writes $`\operatorname{Ind}` for what is
  here the _coinduced_ functor.
* L. Ribes, P. Zalesskii, _Profinite Groups_, Thm. 6.10.5, which uses $`\operatorname{Coind}` by
  that name.
-/

public section

namespace TauCeti.ContCohomology

universe u v

section DegreeZero

variable {G : Type u} [Group G] [TopologicalSpace G] {U : Subgroup G}
  {A : Type v} [AddCommGroup A] [DistribMulAction U A]

variable (G) in
/-- The constant function at a {lean}`U`-invariant coefficient, as an element of
$`\operatorname{Coind}_U^G A`. It is the inverse of the degree-zero Shapiro map. -/
def constCoind (a : H0 U A) : DiscreteCoind G U A :=
  DiscreteCoind.mk G U A (fun _ => (a : A)) (IsLocallyConstant.const _)
    (fun u _ => ((FixedPoints.mem_addSubgroup U A (a : A)).1 a.property u).symm)

/-- The coinduced function {lean}`constCoind G a` is constant with value {lean}`a`. -/
@[simp]
theorem constCoind_apply (a : H0 U A) (g : G) : constCoind G a g = (a : A) := (rfl)

variable [SeparatelyContinuousMul G]

/-- A {lean}`G`-invariant element of $`\operatorname{Coind}_U^G A` is a constant function: right
translation moves $`1` to every point of {lean}`G`. -/
theorem apply_eq_apply_one_of_mem_H0 (f : H0 G (DiscreteCoind G U A)) (g : G) :
    (f : DiscreteCoind G U A) g = (f : DiscreteCoind G U A) 1 :=
  DiscreteCoind.apply_eq_apply_one_of_forall_smul_eq
    ((FixedPoints.mem_addSubgroup G (DiscreteCoind G U A) _).1 f.property) g

/-- The constant coinduced element is {lean}`G`-invariant. -/
theorem constCoind_mem_H0 (a : H0 U A) : constCoind G a ∈ H0 G (DiscreteCoind G U A) :=
  (FixedPoints.mem_addSubgroup G (DiscreteCoind G U A) (constCoind G a)).2 fun _ =>
    DiscreteCoind.ext fun _ => by simp

variable (G U A) in
/-- *Shapiro's lemma in degree zero*, $`H^0(G, \operatorname{Coind}_U^G A) \cong H^0(U, A)`, by
evaluation at $`1`.

A {lean}`G`-invariant element of the coinduced module is constant and the constant it takes is
{lean}`U`-invariant; conversely a {lean}`U`-invariant $`a : A` is
{name}`TauCeti.ContCohomology.constCoind`. Only separate continuity of multiplication on {lean}`G`
is used: neither compactness of {lean}`G` nor closedness of {lean}`U` enters in this degree. -/
def explicitShapiro0 : H0 G (DiscreteCoind G U A) ≃+ H0 U A where
  toFun f := ⟨(f : DiscreteCoind G U A) 1, (FixedPoints.mem_addSubgroup U A _).2 fun u => by
    rw [← DiscreteCoind.apply_coe, apply_eq_apply_one_of_mem_H0 f]⟩
  invFun a := ⟨constCoind G a, constCoind_mem_H0 a⟩
  left_inv f := Subtype.ext (DiscreteCoind.ext fun g => by
    rw [constCoind_apply, apply_eq_apply_one_of_mem_H0 f])
  right_inv a := Subtype.ext (constCoind_apply a 1)
  map_add' _ _ := (rfl)

/-- The degree-zero Shapiro map evaluates a {lean}`G`-invariant coinduced function at $`1`. -/
@[simp]
theorem explicitShapiro0_apply (f : H0 G (DiscreteCoind G U A)) :
    (explicitShapiro0 G U A f : A) = (f : DiscreteCoind G U A) 1 := (rfl)

/-- The inverse degree-zero Shapiro map sends $`a \in A^U` to the constant function with value
{lean}`a`. -/
@[simp]
theorem explicitShapiro0_symm_apply (a : H0 U A) :
    ((explicitShapiro0 G U A).symm a : DiscreteCoind G U A) = constCoind G a := (rfl)

variable (G U A) in
/-- The degree-zero Shapiro isomorphism is the compatible-pair pullback along the inclusion
$`U \hookrightarrow G` and evaluation at $`1`, like the forward Shapiro maps in degrees one and two.
-/
theorem explicitShapiro0_eq_explicitMap0 (f : H0 G (DiscreteCoind G U A)) :
    explicitShapiro0 G U A f =
      explicitMap0 G (DiscreteCoind G U A) (ContinuousMonoidHom.subgroupSubtype U : U →* G)
        (DiscreteCoind.eval G U A) (fun u f => DiscreteCoind.eval_smul u f) f :=
  Subtype.ext ((explicitShapiro0_apply f).trans
    ((coe_explicitMap0 _ _ _ _ _ f).trans (DiscreteCoind.eval_apply _)).symm)

end DegreeZero

section Lift

variable {G : Type u} [Group G] {U : Subgroup G} {A : Type v} (w : G → U) (c : U → A)

/-- The $`0`-cochain {lean}`fun y => c (w y)` transporting a $`1`-cocycle {lean}`c` of {lean}`U`
along a factorization {lean}`w` of {lean}`G` over the right cosets of {lean}`U`. Its failure of
{lean}`U`-equivariance is {lean}`c` itself ({forward}`TauCeti.ContCohomology.shapiroLift_mul`),
which is why its right-translation differences carry a nonzero class. -/
def shapiroLift : G → A := fun y => c (w y)

/-- The lift {lean}`shapiroLift w c` is {lean}`fun y => c (w y)`. -/
@[simp]
theorem shapiroLift_apply (y : G) : shapiroLift w c y = c (w y) := (rfl)

/-- The lift of a continuous cochain along a continuous factorization is continuous. -/
theorem continuous_shapiroLift [TopologicalSpace G] [TopologicalSpace A] (hw : Continuous w)
    (hc : Continuous c) : Continuous (shapiroLift w c) := hc.comp hw

/-- The failure of {lean}`U`-equivariance of the lift of a $`1`-cocycle is the cocycle itself. -/
theorem shapiroLift_mul [AddCommGroup A] [DistribMulAction U A]
    (hwmul : ∀ (u : U) (g : G), w ((u : G) * g) = u * w g)
    (hc : groupCohomology.IsCocycle₁ c) (u : U) (y : G) :
    shapiroLift w c ((u : G) * y) = u • shapiroLift w c y + c u := by
  simp only [shapiroLift_apply, hwmul u y, hc u (w y)]

/-- The right-translation difference of the lift along {lean}`w` is continuous. -/
private theorem continuous_shapiroLift_sub [TopologicalSpace G] [ContinuousMul G]
    [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A] (hw : Continuous w)
    (hc : Continuous c) (g : G) :
    Continuous fun x : G => shapiroLift w c (x * g) - shapiroLift w c x :=
  ((continuous_shapiroLift w c hw hc).comp (continuous_mul_const g)).sub
    (continuous_shapiroLift w c hw hc)

/-- The right-translation difference of the lift of a $`1`-cocycle is {lean}`U`-equivariant. -/
private theorem shapiroLift_sub_mul [AddCommGroup A] [DistribMulAction U A]
    (hwmul : ∀ (u : U) (g : G), w ((u : G) * g) = u * w g)
    (hccoc : groupCohomology.IsCocycle₁ c) (g : G) (u : U) (x : G) :
    shapiroLift w c ((u : G) * x * g) - shapiroLift w c ((u : G) * x) =
      u • (shapiroLift w c (x * g) - shapiroLift w c x) := by
  rw [mul_assoc, shapiroLift_mul w c hwmul hccoc u (x * g), shapiroLift_mul w c hwmul hccoc u x,
    smul_sub]
  abel

end Lift

section Compatibility

variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (U : Subgroup G)
  (A : Type v) [AddCommGroup A] [DistribMulAction U A]

/-- Evaluation at $`1` is a compatible coefficient map for the inclusion $`U \hookrightarrow G`:
this is the hypothesis of {name}`TauCeti.ContCohomology.explicitMap1` that the Shapiro map is the
instance of. It is a named theorem rather than an inline use of
{name}`TauCeti.DiscreteCoind.eval_smul` because the inclusion has to be spelled as
{name}`ContinuousMonoidHom.subgroupSubtype`. -/
theorem eval_subgroupSubtype_smul (u : U) (f : DiscreteCoind G U A) :
    DiscreteCoind.eval G U A (ContinuousMonoidHom.subgroupSubtype U u • f) =
      u • DiscreteCoind.eval G U A f :=
  DiscreteCoind.eval_smul u f

end Compatibility

section DegreeOne

variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (U : Subgroup G) (A : Type v) [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A]
  [DistribMulAction U A]

/-- *The forward Shapiro map on continuous $`1`-cocycles*: restrict a continuous $`1`-cocycle of
{lean}`G` with coefficients in $`\operatorname{Coind}_U^G A` to {lean}`U`, and evaluate its values
at $`1`. -/
noncomputable abbrev shapiroCocycles1 : Z1 G (DiscreteCoind G U A) →+ Z1 U A :=
  cocyclesMap1 G (DiscreteCoind G U A) U A (ContinuousMonoidHom.subgroupSubtype U)
    (DiscreteCoind.eval G U A) DiscreteCoind.continuous_eval (eval_subgroupSubtype_smul G U A)

/-- The Shapiro map on $`1`-cocycles restricts a cocycle {lean}`f` to {lean}`U` and evaluates at
$`1`: {lean}`fun u : U => (f : G → DiscreteCoind G U A) u 1`. -/
@[simp]
theorem shapiroCocycles1_apply (f : Z1 G (DiscreteCoind G U A)) (u : U) :
    (shapiroCocycles1 G U A f : U → A) u = (f : G → DiscreteCoind G U A) (u : G) 1 := by
  simp [cocyclesMap1_apply]

section Factorization

variable {G U A} (w : G → U) (c : U → A) (hw : Continuous w)
  (hwmul : ∀ (u : U) (g : G), w ((u : G) * g) = u * w g) (hccont : Continuous c)
  (hccoc : groupCohomology.IsCocycle₁ c)

/-- *The inverse Shapiro cochain in degree one.* From a continuous $`1`-cocycle {lean}`c` of
{lean}`U` and a continuous factorization {lean}`w` of {lean}`G` over the right cosets of {lean}`U`,
the $`1`-cochain of {lean}`G` with coefficients in $`\operatorname{Coind}_U^G A` whose value at
{lean}`g` is the right-translation difference {lean}`fun x => c (w (x * g)) - c (w x)` of
{name}`TauCeti.ContCohomology.shapiroLift`. -/
noncomputable def coindCochain1 (g : G) : DiscreteCoind G U A :=
  DiscreteCoind.mk G U A (fun x => shapiroLift w c (x * g) - shapiroLift w c x)
    ((IsLocallyConstant.iff_continuous _).2 (continuous_shapiroLift_sub w c hw hccont g))
    (shapiroLift_sub_mul w c hwmul hccoc g)

/-- The inverse Shapiro cochain sends {lean}`g` to the function
{lean}`fun x => c (w (x * g)) - c (w x)`. -/
@[simp]
theorem coindCochain1_apply (g x : G) :
    coindCochain1 w c hw hwmul hccont hccoc g x = c (w (x * g)) - c (w x) := (rfl)

/-- The inverse Shapiro cochain of a $`1`-coboundary of {lean}`U` is a $`1`-coboundary of {lean}`G`,
with the primitive $`x \mapsto w x \cdot \alpha` in $`\operatorname{Coind}_U^G A`. This is what
makes the inverse construction descend to cohomology. -/
theorem coindCochain1_mem_B1_of_mem_B1 (hcB : c ∈ B1 U A) :
    coindCochain1 w c hw hwmul hccont hccoc ∈ B1 G (DiscreteCoind G U A) := by
  obtain ⟨α, hα⟩ := mem_B1_iff.1 hcB
  -- `w x • α = c (w x) + α` is continuous without any continuity of the action on `A`.
  have hcont : Continuous fun x => w x • α := by
    have h : (fun x => w x • α) = fun x => c (w x) + α := funext fun x => by
      rw [← hα, sub_add_cancel]
    exact h ▸ (hccont.comp hw).add continuous_const
  refine mem_B1_iff.2 ⟨DiscreteCoind.mk G U A (fun x => w x • α)
    ((IsLocallyConstant.iff_continuous _).2 hcont)
    (fun u x => by rw [hwmul u x, mul_smul]), fun g => DiscreteCoind.ext fun x => ?_⟩
  simp only [DiscreteCoind.coe_sub, Pi.sub_apply, DiscreteCoind.coe_smul,
    DiscreteCoind.mk_apply, coindCochain1_apply, ← hα]
  abel

/-- *Every continuous $`1`-cocycle of {lean}`G` is rebuilt from its Shapiro image*, up to the
explicit coboundary whose primitive is {lean}`fun y => (f : G → DiscreteCoind G U A) y 1 - c (w y)`,
where {lean}`c` is the Shapiro image of {lean}`f`. With
{forward}`TauCeti.ContCohomology.shapiroCocycles1_coindCocycle1` this is what makes the Shapiro map
bijective. -/
theorem sub_coindCochain1_mem_B1 (f : Z1 G (DiscreteCoind G U A))
    (hfc : (shapiroCocycles1 G U A f : U → A) = c) :
    (f : G → DiscreteCoind G U A) - coindCochain1 w c hw hwmul hccont hccoc ∈
      B1 G (DiscreteCoind G U A) := by
  have hfcoc := (mem_Z1_iff.1 f.property).2
  have hval : ∀ (u : U) (y : G), (f : G → DiscreteCoind G U A) ((u : G) * y) 1 =
      u • (f : G → DiscreteCoind G U A) y 1 + c u := fun u y => by
    rw [hfcoc (u : G) y]
    simp [← hfc]
  refine mem_B1_iff.2 ⟨DiscreteCoind.mk G U A
    (fun y => (f : G → DiscreteCoind G U A) y 1 - shapiroLift w c y)
    ((IsLocallyConstant.iff_continuous _).2
      (((DiscreteCoind.continuous_apply G U A 1).comp (mem_Z1_iff.1 f.property).1).sub
        (continuous_shapiroLift w c hw hccont)))
    (fun u y => by
      rw [hval u y, shapiroLift_mul w c hwmul hccoc u y, smul_sub]
      abel), fun g => DiscreteCoind.ext fun x => ?_⟩
  have hkey : (f : G → DiscreteCoind G U A) (x * g) 1 =
      (f : G → DiscreteCoind G U A) g x + (f : G → DiscreteCoind G U A) x 1 := by
    rw [hfcoc x g]
    simp
  simp only [DiscreteCoind.coe_sub, Pi.sub_apply, DiscreteCoind.coe_smul,
    DiscreteCoind.mk_apply, coindCochain1_apply, shapiroLift_apply, hkey]
  abel

variable [CompactSpace G]

/-- For a compact group {lean}`G`, the inverse Shapiro $`1`-cochain of a continuous $`1`-cocycle
{lean}`c` of {lean}`U` is a continuous $`1`-cocycle of {lean}`G` with coefficients in
$`\operatorname{Coind}_U^G A`.
-/
theorem coindCochain1_mem_Z1 :
    coindCochain1 w c hw hwmul hccont hccoc ∈ Z1 G (DiscreteCoind G U A) := by
  have hL := continuous_shapiroLift w c hw hccont
  refine mem_Z1_iff.2 ⟨Continuous.of_uncurry_coe ?_, fun g h => ?_⟩
  · simp only [Function.uncurry_def, coindCochain1_apply, ← shapiroLift_apply w c]
    exact (hL.comp (continuous_snd.mul continuous_fst)).sub (hL.comp continuous_snd)
  · refine DiscreteCoind.ext fun x => ?_
    simp only [DiscreteCoind.coe_add, Pi.add_apply, DiscreteCoind.coe_smul, coindCochain1_apply,
      ← mul_assoc]
    abel

/-- *The inverse Shapiro cochain, as a continuous $`1`-cocycle.* -/
noncomputable def coindCocycle1 : Z1 G (DiscreteCoind G U A) :=
  ⟨coindCochain1 w c hw hwmul hccont hccoc, coindCochain1_mem_Z1 w c hw hwmul hccont hccoc⟩

/-- The underlying cochain of the inverse Shapiro $`1`-cocycle is {name}`coindCochain1`. -/
@[simp]
theorem coe_coindCocycle1 :
    (coindCocycle1 w c hw hwmul hccont hccoc : G → DiscreteCoind G U A) =
      coindCochain1 w c hw hwmul hccont hccoc := (rfl)

/-- *The Shapiro image of the inverse cochain is the cocycle it was built from*, up to the explicit
coboundary of {lean}`c (w 1)`. That correction term is what makes a normalisation {lean}`w 1 = 1`
unnecessary: it is a coboundary whatever the factorization does at $`1`. -/
theorem shapiroCocycles1_coindCocycle1 :
    (shapiroCocycles1 G U A (coindCocycle1 w c hw hwmul hccont hccoc) : U → A) =
      c + d0 U A (c (w 1)) := by
  funext u
  have h : c (w (u : G)) = u • c (w 1) + c u := by
    simpa using shapiroLift_mul w c hwmul hccoc u 1
  rw [shapiroCocycles1_apply, coe_coindCocycle1, coindCochain1_apply, one_mul, Pi.add_apply,
    d0_apply, h]
  abel

end Factorization

section Equivalence

variable [CompactSpace G] [ContinuousSMul U A]

/-- *The forward Shapiro map on $`H^1`*, the compatible-pair pullback along the inclusion
$`U \hookrightarrow G` and evaluation at $`1`. {forward}`TauCeti.ContCohomology.explicitShapiro1`
upgrades it to an isomorphism. -/
noncomputable abbrev explicitShapiroMap1 : H1 G (DiscreteCoind G U A) →+ H1 U A :=
  explicitMap1 G (DiscreteCoind G U A) U A (ContinuousMonoidHom.subgroupSubtype U)
    (DiscreteCoind.eval G U A) DiscreteCoind.continuous_eval (eval_subgroupSubtype_smul G U A)

variable [TotallyDisconnectedSpace G]

/-- *The forward Shapiro map in degree one is bijective*, which is Shapiro's lemma. Surjectivity
is {name}`TauCeti.ContCohomology.shapiroCocycles1_coindCocycle1` and injectivity combines
{name}`TauCeti.ContCohomology.sub_coindCochain1_mem_B1` with
{name}`TauCeti.ContCohomology.coindCochain1_mem_B1_of_mem_B1`; both run on a continuous right-coset
factorization, which is where closedness of {lean}`U` and profiniteness of {lean}`G` are used. -/
theorem bijective_explicitShapiroMap1 (hU : IsClosed (U : Set G)) :
    Function.Bijective (explicitShapiroMap1 G U A) := by
  obtain ⟨w, -, hw, -, -, hwmul, -, -⟩ := exists_continuous_rightCosetFactorization U hU
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
    induction x using QuotientAddGroup.induction_on with
    | _ f =>
      rw [explicitMap1_mk] at hx
      have h1 := coindCochain1_mem_B1_of_mem_B1 w ((shapiroCocycles1 G U A f : U → A)) hw hwmul
        (mem_Z1_iff.1 (shapiroCocycles1 G U A f).property).1
        (mem_Z1_iff.1 (shapiroCocycles1 G U A f).property).2 (H1pi_eq_zero_iff.1 hx)
      have h2 := sub_coindCochain1_mem_B1 w ((shapiroCocycles1 G U A f : U → A)) hw hwmul
        (mem_Z1_iff.1 (shapiroCocycles1 G U A f).property).1
        (mem_Z1_iff.1 (shapiroCocycles1 G U A f).property).2 f rfl
      exact H1pi_eq_zero_iff.2 (by simpa using (B1 G (DiscreteCoind G U A)).add_mem h2 h1)
  · intro y
    induction y using QuotientAddGroup.induction_on with
    | _ c =>
      refine ⟨(coindCocycle1 w (c : U → A) hw hwmul (mem_Z1_iff.1 c.property).1
          (mem_Z1_iff.1 c.property).2 :
        H1 G (DiscreteCoind G U A)), ?_⟩
      rw [explicitMap1_mk]
      refine H1pi_eq_iff.2 ?_
      have hsub : (shapiroCocycles1 G U A
          (coindCocycle1 w (c : U → A) hw hwmul (mem_Z1_iff.1 c.property).1
              (mem_Z1_iff.1 c.property).2) :
            U → A) - (c : U → A) = d0 U A ((c : U → A) (w 1)) := by
        rw [shapiroCocycles1_coindCocycle1]
        abel
      rw [hsub]
      exact mem_B1_iff.2 ⟨_, fun g => (d0_apply _ g).symm⟩

/-- *Shapiro's lemma in degree one*, $`H^1(G, \operatorname{Coind}_U^G A) \cong H^1(U, A)`, for a
profinite {lean}`G` and a closed subgroup {lean}`U`. The forward map is restriction to {lean}`U`
followed by evaluation at $`1`, and it involves no choice; the continuous section of $`G \to G / U`
is used only to prove it bijective. -/
noncomputable def explicitShapiro1 (hU : IsClosed (U : Set G)) :
    H1 G (DiscreteCoind G U A) ≃+ H1 U A :=
  AddEquiv.ofBijective (explicitShapiroMap1 G U A) (bijective_explicitShapiroMap1 G U A hU)

/-- {name}`explicitShapiro1` is the forward Shapiro map {name}`explicitShapiroMap1` on $`H^1`. -/
@[simp]
theorem explicitShapiro1_apply (hU : IsClosed (U : Set G)) (x : H1 G (DiscreteCoind G U A)) :
    explicitShapiro1 G U A hU x = explicitShapiroMap1 G U A x := (rfl)

/-- The inverse of the Shapiro isomorphism is the section formula, for *every* continuous
right-coset factorization of {lean}`G` over {lean}`U`. Since the equivalence is pinned by its
forward direction, independence of the factorization needs no separate proof. -/
theorem explicitShapiro1_symm_apply (hU : IsClosed (U : Set G)) {w : G → U} (hw : Continuous w)
    (hwmul : ∀ (u : U) (g : G), w ((u : G) * g) = u * w g) (c : Z1 U A) :
    (explicitShapiro1 G U A hU).symm (c : H1 U A) =
      (coindCocycle1 w (c : U → A) hw hwmul (mem_Z1_iff.1 c.property).1
          (mem_Z1_iff.1 c.property).2 :
        H1 G (DiscreteCoind G U A)) := by
  refine (AddEquiv.symm_apply_eq _).2 ?_
  rw [explicitShapiro1_apply, explicitMap1_mk]
  refine H1pi_eq_iff.2 ?_
  have hsub : (c : U → A) - (shapiroCocycles1 G U A
      (coindCocycle1 w (c : U → A) hw hwmul (mem_Z1_iff.1 c.property).1
          (mem_Z1_iff.1 c.property).2) : U → A) =
      -d0 U A ((c : U → A) (w 1)) := by
    rw [shapiroCocycles1_coindCocycle1]
    abel
  rw [hsub]
  exact (B1 U A).neg_mem (mem_B1_iff.2 ⟨_, fun g => (d0_apply _ g).symm⟩)

end Equivalence

end DegreeOne

section DegreeTwo

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {U : Subgroup G} {A : Type v} [AddCommGroup A] [DistribMulAction U A]

/-- The homogeneous form of a $`2`-cochain with coinduced coefficients, evaluated at $`1`, recovers
the cochain along the three points {lean}`y`, $`y g`, $`y g h`. -/
theorem homogeneous2_apply_one (f : G × G → DiscreteCoind G U A) (y g h : G) :
    (homogeneous2 f y (y * g) (y * g * h) : DiscreteCoind G U A) 1 = f (g, h) y := by
  have hy : y⁻¹ * (y * g) = g := by group
  have hyg : (y * g)⁻¹ * (y * g * h) = h := by group
  rw [homogeneous2_apply, hy, hyg, DiscreteCoind.coe_smul, one_mul]

/-- At a point of {lean}`U` the homogeneous form of a $`2`-cochain with coinduced coefficients is
evaluated at $`1` by the defining equivariance. This is the shape in which its continuity is
read off. -/
theorem homogeneous2_coe_apply_one (f : G × G → DiscreteCoind G U A) (u : U) (h₁ h₂ : G) :
    (homogeneous2 f (u : G) h₁ h₂ : DiscreteCoind G U A) 1 =
      u • f ((u : G)⁻¹ * h₁, h₁⁻¹ * h₂) 1 := by
  simp [homogeneous2_apply, DiscreteCoind.coe_smul]

section Primitive

variable (w : G → U)

/-- The {lean}`A`-valued function assembling the primitive that rebuilds a continuous $`2`-cocycle
of {lean}`G` from its Shapiro image: the comparison function
{name}`TauCeti.ContCohomology.homogeneousHomotopy2` of {lean}`f` along {lean}`w`, evaluated at $`1`.
-/
private noncomputable def shapiroPrimitive2 (f : G × G → DiscreteCoind G U A) (p : G × G) : A :=
  (homogeneousHomotopy2 f (fun x : G => ((w x : U) : G)) p.1 p.2 : DiscreteCoind G U A) 1

/-- The defining formula for the primitive, with the pair argument spelled out. -/
private theorem shapiroPrimitive2_eq (f : G × G → DiscreteCoind G U A) (a b : G) :
    shapiroPrimitive2 w f (a, b) =
      (homogeneousHomotopy2 f (fun x : G => ((w x : U) : G)) a b : DiscreteCoind G U A) 1 := (rfl)

/-- The primitive is {lean}`U`-equivariant in its two arguments jointly, which is what makes each of
its sections an element of the coinduced module. -/
private theorem shapiroPrimitive2_smul (hwmul : ∀ (u : U) (g : G), w ((u : G) * g) = u * w g)
    (f : G × G → DiscreteCoind G U A) (u : U) (a b : G) :
    shapiroPrimitive2 w f ((u : G) * a, (u : G) * b) = u • shapiroPrimitive2 w f (a, b) := by
  have hv : ∀ x : G, ((w ((u : G) * x) : U) : G) = (u : G) * ((w x : U) : G) := by
    intro x
    rw [hwmul u x]
    exact Subgroup.coe_mul U u (w x)
  rw [shapiroPrimitive2_eq, shapiroPrimitive2_eq,
    homogeneousHomotopy2_smul f (fun x : G => ((w x : U) : G)) hv a b,
    DiscreteCoind.coe_smul, one_mul, DiscreteCoind.apply_coe]

end Primitive

variable (G) (U) (A) [TopologicalSpace A] [DiscreteTopology A]

/-- *The forward Shapiro map on continuous $`2`-cocycles*: restrict a continuous $`2`-cocycle of
{lean}`G` with coefficients in $`\operatorname{Coind}_U^G A` to {lean}`U`, and evaluate its values
at $`1`. -/
noncomputable def shapiroCocycles2 : Z2 G (DiscreteCoind G U A) →+ Z2 U A :=
  cocyclesMap2 G (DiscreteCoind G U A) U A (ContinuousMonoidHom.subgroupSubtype U)
    (DiscreteCoind.eval G U A) DiscreteCoind.continuous_eval (eval_subgroupSubtype_smul G U A)

/-- The Shapiro map on $`2`-cocycles restricts a cocycle {lean}`f` to $`U \times U` and evaluates at
$`1`: $`(u, v) \mapsto f(u, v)(1)`. -/
@[simp]
theorem shapiroCocycles2_apply (f : Z2 G (DiscreteCoind G U A)) (u v : U) :
    (shapiroCocycles2 G U A f : U × U → A) (u, v) =
      (f : G × G → DiscreteCoind G U A) ((u : G), (v : G)) 1 := by
  simp [shapiroCocycles2, cocyclesMap2_apply]

variable {G U A}

/-- *The Shapiro image has the restricted homogeneous form.* Read at points of {lean}`U` and
evaluated at $`1`, the homogeneous form of a continuous $`2`-cocycle of {lean}`G` with coinduced
coefficients is the homogeneous form of its Shapiro image. -/
theorem homogeneous2_shapiroCocycles2 (f : Z2 G (DiscreteCoind G U A)) (u₀ u₁ u₂ : U) :
    homogeneous2 (shapiroCocycles2 G U A f : U × U → A) u₀ u₁ u₂ =
      (homogeneous2 (f : G × G → DiscreteCoind G U A) (u₀ : G) (u₁ : G) (u₂ : G) :
        DiscreteCoind G U A) 1 := by
  rw [homogeneous2_coe_apply_one, homogeneous2_apply, shapiroCocycles2_apply]
  push_cast
  rfl

section Factorization

variable [ContinuousSMul U A]
variable (w : G → U) (c : U × U → A) (hw : Continuous w)
  (hwmul : ∀ (u : U) (g : G), w ((u : G) * g) = u * w g) (hccont : Continuous c)

/-- *The inverse Shapiro cochain in degree two.* From a continuous $`2`-cochain {lean}`c` of
{lean}`U` and a continuous factorization {lean}`w` of {lean}`G` over the right cosets of {lean}`U`,
the $`2`-cochain of {lean}`G` with coefficients in $`\operatorname{Coind}_U^G A` whose value at
$`(g, h)` is the function $`y \mapsto \operatorname{homogeneous2}(c, w(y), w(y g), w(y g h))`: the
homogeneous form of {lean}`c` read at the three points $`y`, $`y g`, $`y g h` of {lean}`G` pushed
into {lean}`U` by {lean}`w`. -/
noncomputable def coindCochain2 (q : G × G) : DiscreteCoind G U A :=
  DiscreteCoind.mk G U A (fun y => homogeneous2 c (w y) (w (y * q.1)) (w (y * q.1 * q.2)))
    ((IsLocallyConstant.iff_continuous _).2 (continuous_homogeneous2 hccont hw
      (hw.comp (continuous_mul_const _))
      (hw.comp ((continuous_mul_const _).comp (continuous_mul_const _)))))
    (fun u y => by
      have h2 : (u : G) * y * q.1 * q.2 = (u : G) * (y * q.1 * q.2) := by group
      have h1 : (u : G) * y * q.1 = (u : G) * (y * q.1) := by group
      rw [h2, h1, hwmul u y, hwmul u (y * q.1), hwmul u (y * q.1 * q.2)]
      exact homogeneous2_smul c u (w y) (w (y * q.1)) (w (y * q.1 * q.2)))

/-- The inverse Shapiro $`2`-cochain sends $`(g, h)` to the function
$`y \mapsto \operatorname{homogeneous2}(c, w(y), w(y g), w(y g h))`. -/
@[simp]
theorem coindCochain2_apply (g h y : G) :
    coindCochain2 w c hw hwmul hccont (g, h) y =
      homogeneous2 c (w y) (w (y * g)) (w (y * g * h)) := (rfl)

/-- The inverse Shapiro cochain satisfies the $`2`-cocycle identity: at each $`y` it is the
four-term homogeneous relation for {lean}`c` at the four points $`w(y)`, $`w(y g)`, $`w(y g h)`,
$`w(y g h j)`. -/
theorem isCocycle₂_coindCochain2 (hccoc : groupCohomology.IsCocycle₂ c) :
    groupCohomology.IsCocycle₂ (coindCochain2 w c hw hwmul hccont) := by
  intro g h j
  refine DiscreteCoind.ext fun y => ?_
  simp only [DiscreteCoind.coe_add, Pi.add_apply, DiscreteCoind.coe_smul, coindCochain2_apply]
  have e1 : y * (g * h) = y * g * h := by group
  have e2 : y * g * (h * j) = y * g * h * j := by group
  rw [e1, e2]
  exact (homogeneous2_add_eq_add hccoc (w y) (w (y * g)) (w (y * g * h))
    (w (y * g * h * j))).symm

/-- Continuity of the primitive: both of its terms evaluate the cocycle at $`1`, by the defining
equivariance of the coinduced module. -/
private theorem continuous_shapiroPrimitive2 (hw : Continuous w) (f : G × G → DiscreteCoind G U A)
    (hf : Continuous f) : Continuous (shapiroPrimitive2 w f) := by
  have hwa : Continuous fun p : G × G => w p.1 := hw.comp continuous_fst
  have hwb : Continuous fun p : G × G => w p.2 := hw.comp continuous_snd
  have hva : Continuous fun p : G × G => ((w p.1 : U) : G) := continuous_subtypeVal.comp hwa
  have hvb : Continuous fun p : G × G => ((w p.2 : U) : G) := continuous_subtypeVal.comp hwb
  have hkey : shapiroPrimitive2 w f = fun p : G × G =>
      w p.1 • f (((w p.1 : U) : G)⁻¹ * p.1, p.1⁻¹ * p.2) 1 -
        w p.1 • f (((w p.1 : U) : G)⁻¹ * ((w p.2 : U) : G), ((w p.2 : U) : G)⁻¹ * p.2) 1 := by
    funext p
    obtain ⟨a, b⟩ := p
    rw [shapiroPrimitive2_eq, homogeneousHomotopy2_apply]
    simp only [DiscreteCoind.coe_sub, Pi.sub_apply]
    rw [homogeneous2_coe_apply_one, homogeneous2_coe_apply_one]
  rw [hkey]
  exact (continuous_smul.comp (hwa.prodMk ((DiscreteCoind.continuous_apply G U A 1).comp
      (hf.comp ((hva.inv.mul continuous_fst).prodMk (continuous_fst.inv.mul continuous_snd)))))).sub
    (continuous_smul.comp (hwa.prodMk ((DiscreteCoind.continuous_apply G U A 1).comp
      (hf.comp ((hva.inv.mul hvb).prodMk (hvb.inv.mul continuous_snd))))))

variable [CompactSpace G]

/-- For a compact group {lean}`G`, the inverse Shapiro $`2`-cochain of a continuous $`2`-cocycle
{lean}`c` of {lean}`U` is a continuous $`2`-cocycle of {lean}`G` with coefficients in
$`\operatorname{Coind}_U^G A`.
-/
theorem coindCochain2_mem_Z2 (hccoc : groupCohomology.IsCocycle₂ c) :
    coindCochain2 w c hw hwmul hccont ∈ Z2 G (DiscreteCoind G U A) := by
  refine mem_Z2_iff.2 ⟨Continuous.of_uncurry_coe ?_,
    isCocycle₂_coindCochain2 w c hw hwmul hccont hccoc⟩
  have hg : Continuous fun p : (G × G) × G => p.2 * p.1.1 :=
    continuous_snd.mul (continuous_fst.comp continuous_fst)
  refine (continuous_homogeneous2 hccont (hw.comp continuous_snd) (hw.comp hg)
    (hw.comp (hg.mul (continuous_snd.comp continuous_fst)))).congr fun ⟨⟨g, h⟩, y⟩ => ?_
  simp only [Function.uncurry_apply_pair, coindCochain2_apply, Function.comp_apply, Pi.mul_apply]

/-- *The inverse Shapiro cochain, as a continuous $`2`-cocycle.* -/
noncomputable def coindCocycle2 (hccoc : groupCohomology.IsCocycle₂ c) :
    Z2 G (DiscreteCoind G U A) :=
  ⟨coindCochain2 w c hw hwmul hccont, coindCochain2_mem_Z2 w c hw hwmul hccont hccoc⟩

/-- The underlying cochain of the inverse Shapiro $`2`-cocycle is {name}`coindCochain2`. -/
@[simp]
theorem coe_coindCocycle2 (hccoc : groupCohomology.IsCocycle₂ c) :
    (coindCocycle2 w c hw hwmul hccont hccoc : G × G → DiscreteCoind G U A) =
      coindCochain2 w c hw hwmul hccont := (rfl)

/-- *The Shapiro image of the inverse cochain is the cocycle it was built from.* Unlike degree one
there is no correction term: a normalized factorization is the identity on {lean}`U`, so the three
points read by the inverse cochain at $`y = 1` are $`1`, $`u_1` and $`u_1 u_2`. -/
theorem shapiroCocycles2_coindCocycle2 (hccoc : groupCohomology.IsCocycle₂ c) (hw1 : w 1 = 1) :
    (shapiroCocycles2 G U A (coindCocycle2 w c hw hwmul hccont hccoc) : U × U → A) = c := by
  have hwu : ∀ u : U, w (u : G) = u := fun u => by
    have h := hwmul u 1
    rwa [mul_one, hw1, mul_one] at h
  refine funext fun q => ?_
  obtain ⟨u₁, u₂⟩ := q
  have hcoe : ((u₁ : G) * (u₂ : G)) = ((u₁ * u₂ : U) : G) := (Subgroup.coe_mul U u₁ u₂).symm
  rw [shapiroCocycles2_apply, coe_coindCocycle2, coindCochain2_apply, one_mul, hwu u₁, hw1, hcoe,
    hwu (u₁ * u₂), homogeneous2_one_left]
  simp

/-- The inverse Shapiro cochain of a $`2`-coboundary of {lean}`U` is a $`2`-coboundary of {lean}`G`,
with the primitive $`y \mapsto \operatorname{homogeneous1}(\alpha, w(y), w(y g))` built from a
primitive $`\alpha` of {lean}`c`. This is what makes the inverse construction descend to cohomology.
-/
theorem coindCochain2_mem_B2_of_mem_B2 (hcB : c ∈ B2 U A) :
    coindCochain2 w c hw hwmul hccont ∈ B2 G (DiscreteCoind G U A) := by
  obtain ⟨α, hαcont, hα⟩ := mem_B2_iff.1 hcB
  have hN : Continuous fun p : G × G => homogeneous1 α (w p.1) (w p.2) :=
    continuous_homogeneous1 hαcont (hw.comp continuous_fst) (hw.comp continuous_snd)
  refine mem_B2_iff.2 ⟨fun g => DiscreteCoind.mk G U A
    (fun y => homogeneous1 α (w y) (w (y * g)))
    ((IsLocallyConstant.iff_continuous _).2 (continuous_homogeneous1 hαcont hw
      (hw.comp (continuous_mul_const _))))
    (fun u y => by
      have h1 : (u : G) * y * g = (u : G) * (y * g) := by group
      rw [h1, hwmul u y, hwmul u (y * g)]
      exact homogeneous1_smul α u (w y) (w (y * g))), ?_, ?_⟩
  · refine Continuous.of_uncurry_coe ?_
    simp only [Function.uncurry_def, DiscreteCoind.mk_apply]
    exact hN.comp (continuous_snd.prodMk (continuous_snd.mul continuous_fst))
  · refine funext fun q => ?_
    obtain ⟨g, h⟩ := q
    refine DiscreteCoind.ext fun y => ?_
    simp only [d1_apply, DiscreteCoind.coe_add, DiscreteCoind.coe_sub, Pi.add_apply,
      Pi.sub_apply, DiscreteCoind.coe_smul, DiscreteCoind.mk_apply, coindCochain2_apply, ← hα]
    have hy : y * (g * h) = y * g * h := by group
    rw [hy, homogeneous2_d1]

/-- *Every continuous $`2`-cocycle of {lean}`G` is rebuilt from its Shapiro image*, up to the
explicit coboundary whose primitive is the comparison function of
{name}`TauCeti.ContCohomology.homogeneous2_sub_comp` along {lean}`w`, evaluated at $`1`. With
{name}`TauCeti.ContCohomology.shapiroCocycles2_coindCocycle2` this is what makes the Shapiro map
bijective. -/
theorem sub_coindCochain2_mem_B2 (f : Z2 G (DiscreteCoind G U A))
    (hfc : (shapiroCocycles2 G U A f : U × U → A) = c) :
    (f : G × G → DiscreteCoind G U A) - coindCochain2 w c hw hwmul hccont ∈
      B2 G (DiscreteCoind G U A) := by
  have hfcont : Continuous (f : G × G → DiscreteCoind G U A) := (mem_Z2_iff.1 f.property).1
  have hfcoc : groupCohomology.IsCocycle₂ (f : G × G → DiscreteCoind G U A) :=
    (mem_Z2_iff.1 f.property).2
  have hN : Continuous (shapiroPrimitive2 w (f : G × G → DiscreteCoind G U A)) :=
    continuous_shapiroPrimitive2 w hw (f : G × G → DiscreteCoind G U A) hfcont
  refine mem_B2_iff.2 ⟨fun g => DiscreteCoind.mk G U A
    (fun y => shapiroPrimitive2 w (f : G × G → DiscreteCoind G U A) (y, y * g))
    ((IsLocallyConstant.iff_continuous _).2
      (hN.comp (continuous_id.prodMk (continuous_mul_const g))))
    (fun u y => by
      have hu : (u : G) * y * g = (u : G) * (y * g) := by group
      rw [hu]
      exact shapiroPrimitive2_smul w hwmul (f : G × G → DiscreteCoind G U A) u y (y * g)),
    ?_, ?_⟩
  · refine Continuous.of_uncurry_coe ?_
    simp only [Function.uncurry_def, DiscreteCoind.mk_apply]
    exact hN.comp (continuous_snd.prodMk (continuous_snd.mul continuous_fst))
  · refine funext fun q => ?_
    obtain ⟨g, h⟩ := q
    refine DiscreteCoind.ext fun y => ?_
    have key := congrArg (fun F : DiscreteCoind G U A => F (1 : G))
      (homogeneous2_sub_comp hfcoc (fun x : G => ((w x : U) : G)) y (y * g) (y * g * h))
    simp only [DiscreteCoind.coe_sub, DiscreteCoind.coe_add, Pi.sub_apply, Pi.add_apply] at key
    rw [homogeneous2_apply_one] at key
    simp only [d1_apply, DiscreteCoind.coe_sub, DiscreteCoind.coe_add, Pi.sub_apply,
      Pi.add_apply, DiscreteCoind.coe_smul, DiscreteCoind.mk_apply, coindCochain2_apply,
      shapiroPrimitive2_eq]
    have hy : y * (g * h) = y * g * h := by group
    rw [hy, ← hfc, homogeneous2_shapiroCocycles2]
    exact key.symm

end Factorization

section Equivalence

variable (G U A) [CompactSpace G] [ContinuousSMul U A]

/-- *The forward Shapiro map on $`H^2`*, the compatible-pair pullback along the inclusion
$`U \hookrightarrow G` and evaluation at $`1`. {forward}`TauCeti.ContCohomology.explicitShapiro2`
upgrades it to an isomorphism. -/
noncomputable def explicitShapiroMap2 : H2 G (DiscreteCoind G U A) →+ H2 U A :=
  explicitMap2 G (DiscreteCoind G U A) U A (ContinuousMonoidHom.subgroupSubtype U)
    (DiscreteCoind.eval G U A) DiscreteCoind.continuous_eval (eval_subgroupSubtype_smul G U A)

/-- The forward Shapiro map on $`H^2` is the compatible-pair pullback along the inclusion
$`U \hookrightarrow G` and the counit $`\operatorname{Coind}_U^G A \to A`; this is how it is
compared with the canonical map. -/
theorem explicitShapiroMap2_def :
    explicitShapiroMap2 G U A =
      explicitMap2 G (DiscreteCoind G U A) U A (ContinuousMonoidHom.subgroupSubtype U)
        (DiscreteCoind.eval G U A) DiscreteCoind.continuous_eval
        (eval_subgroupSubtype_smul G U A) := (rfl)

/-- *The characteristic property of the forward Shapiro map on $`H^2`*: it sends the class of a
continuous $`2`-cocycle to the class of its Shapiro image. Together with
{name}`TauCeti.ContCohomology.shapiroCocycles2_apply` this determines the map, so consumers never
need to unfold it. -/
@[simp]
theorem explicitShapiroMap2_mk (f : Z2 G (DiscreteCoind G U A)) :
    explicitShapiroMap2 G U A (f : H2 G (DiscreteCoind G U A)) =
      (shapiroCocycles2 G U A f : H2 U A) :=
  explicitMap2_mk G (DiscreteCoind G U A) U A _ _ _ _ f

variable [TotallyDisconnectedSpace G]

/-- *The forward Shapiro map in degree two is bijective*, which is Shapiro's lemma. Surjectivity
is {name}`TauCeti.ContCohomology.shapiroCocycles2_coindCocycle2` and injectivity combines
{name}`TauCeti.ContCohomology.sub_coindCochain2_mem_B2` with
{name}`TauCeti.ContCohomology.coindCochain2_mem_B2_of_mem_B2`; both run on a continuous right-coset
factorization, which is where closedness of {lean}`U` and profiniteness of {lean}`G` are used. -/
theorem bijective_explicitShapiroMap2 (hU : IsClosed (U : Set G)) :
    Function.Bijective (explicitShapiroMap2 G U A) := by
  obtain ⟨w, -, hw, -, -, hwmul, -, hw1⟩ := exists_continuous_rightCosetFactorization U hU
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
    induction x using QuotientAddGroup.induction_on with
    | _ f =>
      rw [explicitShapiroMap2_mk] at hx
      have hcont : Continuous (shapiroCocycles2 G U A f : U × U → A) :=
        (mem_Z2_iff.1 (shapiroCocycles2 G U A f).property).1
      have h1 := coindCochain2_mem_B2_of_mem_B2 w (shapiroCocycles2 G U A f : U × U → A) hw hwmul
        hcont (H2pi_eq_zero_iff.1 hx)
      have h2 := sub_coindCochain2_mem_B2 w (shapiroCocycles2 G U A f : U × U → A) hw hwmul
        hcont f rfl
      exact H2pi_eq_zero_iff.2 (by simpa using (B2 G (DiscreteCoind G U A)).add_mem h2 h1)
  · intro y
    induction y using QuotientAddGroup.induction_on with
    | _ c =>
      refine ⟨(coindCocycle2 w (c : U × U → A) hw hwmul (mem_Z2_iff.1 c.property).1
        (mem_Z2_iff.1 c.property).2 : H2 G (DiscreteCoind G U A)), ?_⟩
      rw [explicitShapiroMap2_mk]
      congr 1
      exact Subtype.ext (shapiroCocycles2_coindCocycle2 w (c : U × U → A) hw hwmul
        (mem_Z2_iff.1 c.property).1 (mem_Z2_iff.1 c.property).2 hw1)

/-- *Shapiro's lemma in degree two*, $`H^2(G, \operatorname{Coind}_U^G A) \cong H^2(U, A)`, for a
profinite {lean}`G` and a closed subgroup {lean}`U`. The forward map is restriction to {lean}`U`
followed by evaluation at $`1`, and it involves no choice; the continuous section of $`G \to G / U`
is used only to prove it bijective. -/
noncomputable def explicitShapiro2 (hU : IsClosed (U : Set G)) :
    H2 G (DiscreteCoind G U A) ≃+ H2 U A :=
  AddEquiv.ofBijective (explicitShapiroMap2 G U A) (bijective_explicitShapiroMap2 G U A hU)

/-- {name}`explicitShapiro2` is the forward Shapiro map {name}`explicitShapiroMap2` on $`H^2`. -/
@[simp]
theorem explicitShapiro2_apply (hU : IsClosed (U : Set G)) (x : H2 G (DiscreteCoind G U A)) :
    explicitShapiro2 G U A hU x = explicitShapiroMap2 G U A x := (rfl)

/-- The inverse of the degree-two Shapiro isomorphism is the section formula, for every continuous
right-coset factorization of {lean}`G` over {lean}`U`. For a normalized factorization the formula is
exact on cocycles; an arbitrary factorization gives the same cohomology class by
{name}`TauCeti.ContCohomology.sub_coindCochain2_mem_B2`. -/
theorem explicitShapiro2_symm_apply (hU : IsClosed (U : Set G)) {w : G → U} (hw : Continuous w)
    (hwmul : ∀ (u : U) (g : G), w ((u : G) * g) = u * w g) (c : Z2 U A) :
    (explicitShapiro2 G U A hU).symm (c : H2 U A) =
      (coindCocycle2 w (c : U × U → A) hw hwmul (mem_Z2_iff.1 c.property).1
          (mem_Z2_iff.1 c.property).2 :
        H2 G (DiscreteCoind G U A)) := by
  obtain ⟨w₀, -, hw₀, -, -, hwmul₀, -, hw₀1⟩ :=
    exists_continuous_rightCosetFactorization U hU
  let f₀ : Z2 G (DiscreteCoind G U A) := coindCocycle2 w₀ (c : U × U → A) hw₀ hwmul₀
    (mem_Z2_iff.1 c.property).1 (mem_Z2_iff.1 c.property).2
  have hf₀ : (shapiroCocycles2 G U A f₀ : U × U → A) = c :=
    shapiroCocycles2_coindCocycle2 w₀ (c : U × U → A) hw₀ hwmul₀
      (mem_Z2_iff.1 c.property).1 (mem_Z2_iff.1 c.property).2 hw₀1
  calc
    (explicitShapiro2 G U A hU).symm (c : H2 U A) = (f₀ : H2 G (DiscreteCoind G U A)) := by
      refine (AddEquiv.symm_apply_eq _).2 ?_
      rw [explicitShapiro2_apply, explicitShapiroMap2_mk]
      exact congrArg (H2pi U A) (Subtype.ext hf₀.symm)
    _ = (coindCocycle2 w (c : U × U → A) hw hwmul (mem_Z2_iff.1 c.property).1
        (mem_Z2_iff.1 c.property).2 : H2 G (DiscreteCoind G U A)) := by
      refine H2pi_eq_iff.2 ?_
      exact sub_coindCochain2_mem_B2 w (c : U × U → A) hw hwmul
        (mem_Z2_iff.1 c.property).1 f₀ hf₀

end Equivalence

end DegreeTwo

end TauCeti.ContCohomology
