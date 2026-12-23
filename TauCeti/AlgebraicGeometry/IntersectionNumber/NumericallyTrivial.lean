/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Fibers.Composition
public import TauCeti.AlgebraicGeometry.IntersectionNumber.FieldTower
public import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveLine.Basic
public import TauCeti.AlgebraicGeometry.ResidueField
import scripts.DocRoles

set_option doc.verso true

/-!
# Numerically trivial line-bundle classes

Let $`X` be a scheme over a field $`k`. A line-bundle class $`a` on $`X` is _numerically trivial_,
$`a \equiv 0`, when its intersection number $`(a \cdot C) = \deg_k (a|_C)` vanishes for every
integral closed curve $`C \subseteq X`, singular curves included. For a morphism
$`f : X \longrightarrow S`, a class $`a` on $`X` is _relatively numerically trivial_,
$`a \equiv_f 0`, when for every point $`s` of $`S` its pullback to the scheme-theoretic fibre
$`X_s = X \times_S \operatorname{Spec} \kappa(s)` is numerically trivial over the residue field
$`\kappa(s)`; all fibres are tested, and degrees are always taken over $`\kappa(s)`.

Both conditions are stated on the Picard group $`\operatorname{Pic} X`
({forward_lean (ns := TauCeti.AlgebraicGeometry.LineBundleClass.RelNumericallyTrivial)}`LineBundleClass X`),
so they depend only on the isomorphism class of an invertible sheaf. When $`X` is proper over $`k`
(respectively $`f` is proper), every test curve is a proper integral curve, on which the
intersection number is additive; hence the numerically trivial classes form a subgroup
$`\operatorname{Pic}^{\tau}(X/k)` of $`\operatorname{Pic} X` (respectively
$`\operatorname{Pic}^{\tau}(X/S)`). The quotients by these subgroups are the numerical groups
$`\operatorname{Num}(X/k)` and $`\operatorname{Num}(X/S)`.

Numerical triviality is weaker than triviality, but it is not vacuous: on the projective line a
class is numerically trivial exactly when it is trivial, since the degree of $`\mathcal{O}(n)` is
$`n`. On the other hand every class pulled back from the base is relatively numerically trivial, so
that $`\operatorname{Pic}^{\tau}(S/S) = \operatorname{Pic} S` for the identity of $`S` even when
$`\operatorname{Pic} S` is nontrivial.

## Main declarations

* {forward (full := TauCeti.AlgebraicGeometry.LineBundleClass.NumericallyTrivial)}`LineBundleClass.NumericallyTrivial`
  applied to $`k`, $`x` and $`a`: the class $`a` on a scheme $`X` with structure morphism
  $`x : X \longrightarrow \operatorname{Spec} k` has degree zero on every integral closed curve of
  $`X` over $`k`;
* {forward (full := TauCeti.AlgebraicGeometry.LineBundleClass.numericallyTrivialClasses)}`LineBundleClass.numericallyTrivialClasses`
  applied to $`k` and $`x`: for $`X` proper over $`k`, the subgroup
  $`\operatorname{Pic}^{\tau}(X/k)` of numerically trivial classes;
* {forward (full := TauCeti.AlgebraicGeometry.LineBundleClass.NumericallyTrivial.pullback_of_isClosedImmersion)}`LineBundleClass.NumericallyTrivial.pullback_of_isClosedImmersion`:
  numerical triviality restricts to closed subschemes, and pullback along an isomorphism reflects it
  ({forward (full := TauCeti.AlgebraicGeometry.LineBundleClass.numericallyTrivial_pullback_iff_of_isIso)}`LineBundleClass.numericallyTrivial_pullback_iff_of_isIso`);
* {forward (full := TauCeti.AlgebraicGeometry.LineBundleClass.NumericallyTrivial.restrictScalars)}`LineBundleClass.NumericallyTrivial.restrictScalars`
  and
  {forward (full := TauCeti.AlgebraicGeometry.LineBundleClass.numericallyTrivial_iff_of_finiteDimensional)}`LineBundleClass.numericallyTrivial_iff_of_finiteDimensional`:
  for a field extension $`K / k`, numerical triviality over $`K` implies numerical triviality over
  $`k`, and the two agree when $`K / k` is finite, because restriction of scalars multiplies degrees
  by $`[K : k]`;
* {forward (full := TauCeti.AlgebraicGeometry.LineBundleClass.NumericallyTrivial.eulerDegree_eq_zero)}`LineBundleClass.NumericallyTrivial.eulerDegree_eq_zero`:
  on an integral curve, a numerically trivial class has degree zero;
* {forward (full := TauCeti.AlgebraicGeometry.projectiveLine.numericallyTrivial_iff_eq_one)}`projectiveLine.numericallyTrivial_iff_eq_one`:
  on $`\mathbb{P}^1_k` the numerically trivial classes are exactly the trivial class, so that
  $`\operatorname{Pic}^{\tau}(\mathbb{P}^1_k/k) = \bot`
  ({forward (full := TauCeti.AlgebraicGeometry.projectiveLine.numericallyTrivialClasses_eq_bot)}`projectiveLine.numericallyTrivialClasses_eq_bot`);
* {forward_lean (ns := TauCeti.AlgebraicGeometry.LineBundleClass.RelNumericallyTrivial)}`LineBundleClass.RelNumericallyTrivial f a`:
  relative numerical triviality $`a \equiv_f 0`, tested on the scheme-theoretic fibres of $`f`;
* {forward (full := TauCeti.AlgebraicGeometry.LineBundleClass.relNumericallyTrivialClasses)}`LineBundleClass.relNumericallyTrivialClasses`
  applied to $`f`: for proper $`f`, the subgroup $`\operatorname{Pic}^{\tau}(X/S)`;
* {forward (full := TauCeti.AlgebraicGeometry.LineBundleClass.relNumericallyTrivial_pullback)}`LineBundleClass.relNumericallyTrivial_pullback`:
  $`f^* N \equiv_f 0` for every class $`N` on $`S`, so that
  $`f^*(\operatorname{Pic} S) \le \operatorname{Pic}^{\tau}(X/S)`
  ({forward (full := TauCeti.AlgebraicGeometry.LineBundleClass.range_pullbackHom_le)}`LineBundleClass.range_pullbackHom_le`)
  and $`\operatorname{Pic}^{\tau}(S/S) = \operatorname{Pic} S`
  ({forward (full := TauCeti.AlgebraicGeometry.LineBundleClass.relNumericallyTrivialClasses_id)}`LineBundleClass.relNumericallyTrivialClasses_id`);
* {forward (full := TauCeti.AlgebraicGeometry.LineBundleClass.RelNumericallyTrivial.pullback_of_isClosedImmersion)}`LineBundleClass.RelNumericallyTrivial.pullback_of_isClosedImmersion`:
  if $`a \equiv_f 0` and $`j : Z \longrightarrow X` is a closed immersion then
  $`j^* a \equiv_{j \gg f} 0`;
* {forward (full := TauCeti.AlgebraicGeometry.LineBundleClass.relNumericallyTrivial_iff_numericallyTrivial)}`LineBundleClass.relNumericallyTrivial_iff_numericallyTrivial`:
  relative to a structure morphism $`x : X \longrightarrow \operatorname{Spec} k`, relative
  numerical triviality is numerical triviality over $`k`, through the identification of $`X` with
  its fibre over the point of $`\operatorname{Spec} k`; for proper $`x` the two subgroups agree
  ({forward (full := TauCeti.AlgebraicGeometry.LineBundleClass.relNumericallyTrivialClasses_eq_numericallyTrivialClasses)}`LineBundleClass.relNumericallyTrivialClasses_eq_numericallyTrivialClasses`).

## References

* S. L. Kleiman, _The Picard scheme_, in _Fundamental Algebraic Geometry_, Mathematical Surveys
  and Monographs 123, AMS, 2005, Definition 6.1.
* B. Bhatt et al., *Globally +-regular varieties and the minimal model program for threefolds in
  mixed characteristic*, Publ. Math. IHÉS 138 (2023), Remark 2.22.
* [The Stacks Project, Section 33.45](https://stacks.math.columbia.edu/tag/0BEL): numerical
  intersections on proper schemes over a field.
-/

public section

open CategoryTheory Limits AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry

universe u

namespace LineBundleClass

section Absolute

variable (k : Type u) [Field k] {X : Scheme.{u}} (x : X ⟶ Spec (.of k))

/-- A line-bundle class {lean}`a` on a scheme {lean}`X` with structure morphism
$`x : X \longrightarrow \operatorname{Spec} k` is *numerically trivial* when its intersection number
over {lean}`k` with every integral closed curve $`C \subseteq X` vanishes. The curve is a
{lean}`k`-scheme through its closed immersion $`i : C \longrightarrow X`, and singular curves are
included. -/
def NumericallyTrivial (a : LineBundleClass X) : Prop :=
  ∀ (C : Scheme.{u}) [IsIntegral C] [C.Over (Spec (.of k))] (i : C ⟶ X) [IsClosedImmersion i],
    C ↘ Spec (.of k) = i ≫ x → topologicalKrullDim C = 1 → intersectionNumber k i a = 0

/-- Numerical triviality unfolded: vanishing of the intersection number with every integral closed
curve over {lean}`k`. -/
theorem numericallyTrivial_iff (a : LineBundleClass X) :
    NumericallyTrivial k x a ↔ ∀ (C : Scheme.{u}) [IsIntegral C] [C.Over (Spec (.of k))]
      (i : C ⟶ X) [IsClosedImmersion i], C ↘ Spec (.of k) = i ≫ x →
        topologicalKrullDim C = 1 → intersectionNumber k i a = 0 :=
  Iff.rfl

variable {k x}

/-- The intersection number of a numerically trivial class with an integral closed curve over
{lean}`k` vanishes. -/
theorem NumericallyTrivial.intersectionNumber_eq_zero {a : LineBundleClass X}
    (ha : NumericallyTrivial k x a) {C : Scheme.{u}} [IsIntegral C] [C.Over (Spec (.of k))]
    (i : C ⟶ X) [IsClosedImmersion i] (hi : C ↘ Spec (.of k) = i ≫ x)
    (hC : topologicalKrullDim C = 1) : intersectionNumber k i a = 0 :=
  ha C i hi hC

variable (k x) in
/-- The trivial class is numerically trivial. -/
@[simp]
theorem numericallyTrivial_one : NumericallyTrivial k x (1 : LineBundleClass X) :=
  fun _ _ _ i _ _ _ ↦ intersectionNumber_one k i

section Proper

variable [IsProper x] {a b : LineBundleClass X}

/-- On a proper {lean}`k`-scheme, a product of numerically trivial classes is numerically trivial.
-/
theorem NumericallyTrivial.mul (ha : NumericallyTrivial k x a) (hb : NumericallyTrivial k x b) :
    NumericallyTrivial k x (a * b) := fun _ _ _ i _ hi hC ↦ by
  rw [intersectionNumber_mul_of_isClosedImmersion k i hi hC, ha.intersectionNumber_eq_zero i hi hC,
    hb.intersectionNumber_eq_zero i hi hC, add_zero]

/-- On a proper {lean}`k`-scheme, the inverse of a numerically trivial class is numerically
trivial. -/
theorem NumericallyTrivial.inv (ha : NumericallyTrivial k x a) : NumericallyTrivial k x a⁻¹ :=
  fun _ _ _ i _ hi hC ↦ by
    rw [intersectionNumber_inv_of_isClosedImmersion k i hi hC,
      ha.intersectionNumber_eq_zero i hi hC, neg_zero]

/-- On a proper {lean}`k`-scheme, a class is numerically trivial exactly when its inverse is. -/
@[simp]
theorem numericallyTrivial_inv_iff : NumericallyTrivial k x a⁻¹ ↔ NumericallyTrivial k x a :=
  ⟨fun h ↦ inv_inv a ▸ h.inv, NumericallyTrivial.inv⟩

variable (k x) in
/-- The subgroup $`\operatorname{Pic}^{\tau}(X/k)` of numerically trivial classes on a proper
{lean}`k`-scheme {lean}`X`. The quotient by it is the numerical group $`\operatorname{Num}(X/k)`. -/
def numericallyTrivialClasses : Subgroup (LineBundleClass X) where
  carrier := {a | NumericallyTrivial k x a}
  mul_mem' := NumericallyTrivial.mul
  one_mem' := numericallyTrivial_one k x
  inv_mem' := NumericallyTrivial.inv

/-- Membership in $`\operatorname{Pic}^{\tau}(X/k)` is numerical triviality. -/
@[simp]
theorem mem_numericallyTrivialClasses :
    a ∈ numericallyTrivialClasses k x ↔ NumericallyTrivial k x a :=
  Iff.rfl

end Proper

/-- Numerical triviality restricts to closed subschemes: if {lean}`a` is numerically trivial on
{lean}`X` and $`j : Z \longrightarrow X` is a closed immersion, then $`j^* a` is numerically trivial
on {lean}`Z`. -/
theorem NumericallyTrivial.pullback_of_isClosedImmersion {Z : Scheme.{u}} (j : Z ⟶ X)
    [IsClosedImmersion j] {a : LineBundleClass X} (ha : NumericallyTrivial k x a) :
    NumericallyTrivial k (j ≫ x) (pullback j a) := fun C _ _ i _ hi hC ↦ by
  rw [intersectionNumber_pullback]
  exact ha.intersectionNumber_eq_zero (i ≫ j) (hi.trans (Category.assoc _ _ _).symm) hC

/-- Numerical triviality is invariant under isomorphisms: for an isomorphism
$`g : Y \longrightarrow X`, the class $`g^* a` is numerically trivial over {lean}`k` exactly when
{lean}`a` is. -/
theorem numericallyTrivial_pullback_iff_of_isIso {Y : Scheme.{u}} (g : Y ⟶ X) [IsIso g]
    {a : LineBundleClass X} :
    NumericallyTrivial k (g ≫ x) (pullback g a) ↔ NumericallyTrivial k x a := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.pullback_of_isClosedImmersion g⟩
  simpa [pullback_comp, pullback_id] using h.pullback_of_isClosedImmersion (inv g)

/-- *Degree on a curve.* A numerically trivial class on an integral {lean}`k`-scheme of dimension
one has degree zero: the scheme is itself one of the test curves. -/
theorem NumericallyTrivial.eulerDegree_eq_zero [X.Over (Spec (.of k))] [IsIntegral X]
    (hX : topologicalKrullDim X = 1) {a : LineBundleClass X}
    (ha : NumericallyTrivial k (X ↘ Spec (.of k)) a) : eulerDegree k a = 0 := by
  simpa [intersectionNumber_def] using
    ha.intersectionNumber_eq_zero (𝟙 X) (Category.id_comp _).symm hX

end Absolute

section RestrictScalars

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {X : Scheme.{u}}
  {x : X ⟶ Spec (.of K)} {a : LineBundleClass X}

/-- *Restriction of scalars.* Let $`K / k` be a field extension and
$`x : X \longrightarrow \operatorname{Spec} K`. A class numerically trivial over {lean}`K` is
numerically trivial over {lean}`k`, for {lean}`X` regarded as a {lean}`k`-scheme through
$`\operatorname{Spec} K \longrightarrow \operatorname{Spec} k`: an integral closed curve of
{lean}`X` over {lean}`k` lies over {lean}`K` through {lean}`X`, and its degree over {lean}`k` is
$`[K : k]` times its degree over {lean}`K`. -/
theorem NumericallyTrivial.restrictScalars (h : NumericallyTrivial K x a) :
    NumericallyTrivial k (x ≫ Spec.map (CommRingCat.ofHom (algebraMap k K))) a :=
  fun C _ _ i _ hi hC ↦ by
    let : C.Over (Spec (.of K)) := ⟨i ≫ x⟩
    -- Under the local `Over` instance, `C ↘ Spec K` is by definition `i ≫ x`.
    have hK : C ↘ Spec (.of K) = i ≫ x := rfl
    rw [intersectionNumber_eq_finrank_mul (κ := K) i (by rw [hK, hi, Category.assoc]),
      h.intersectionNumber_eq_zero i hK hC, mul_zero]

/-- *Numerical triviality along a finite extension.* Let $`K / k` be a finite field extension and
$`x : X \longrightarrow \operatorname{Spec} K`. A class is numerically trivial over {lean}`k`
exactly when it is numerically trivial over {lean}`K`: the integral closed curves of {lean}`X` over
{lean}`k` and over {lean}`K` are the same, and their degrees over {lean}`k` are $`[K : k] \ne 0`
times their degrees over {lean}`K`. -/
theorem numericallyTrivial_iff_of_finiteDimensional [FiniteDimensional k K] :
    NumericallyTrivial k (x ≫ Spec.map (CommRingCat.ofHom (algebraMap k K))) a ↔
      NumericallyTrivial K x a := by
  refine ⟨fun h C _ _ i _ hi hC ↦ ?_, NumericallyTrivial.restrictScalars⟩
  let : C.Over (Spec (.of k)) :=
    ⟨(C ↘ Spec (.of K)) ≫ Spec.map (CommRingCat.ofHom (algebraMap k K))⟩
  -- Under the local `Over` instance, `C ↘ Spec k` is by definition `(C ↘ Spec K) ≫ Spec.map _`.
  have hk : C ↘ Spec (.of k) =
      (C ↘ Spec (.of K)) ≫ Spec.map (CommRingCat.ofHom (algebraMap k K)) := rfl
  have h₀ := h.intersectionNumber_eq_zero i (by rw [hk, hi, Category.assoc]) hC
  rw [intersectionNumber_eq_finrank_mul i rfl] at h₀
  exact (mul_eq_zero.mp h₀).resolve_left (by exact_mod_cast Module.finrank_pos.ne')

end RestrictScalars

section Relative

variable {X Y S : Scheme.{u}}

/-- *Relative numerical triviality* $`a \equiv_f 0` of a line-bundle class {lean}`a` on {lean}`X`
for a morphism $`f : X \longrightarrow S`: for every point $`s` of {lean}`S`, the pullback of
{lean}`a` to the scheme-theoretic fibre $`X_s = X \times_S \operatorname{Spec} \kappa(s)` is
numerically trivial over the residue field $`\kappa(s)`. -/
def RelNumericallyTrivial (f : X ⟶ S) (a : LineBundleClass X) : Prop :=
  ∀ s : S, NumericallyTrivial (S.residueField s) (f.fiberToSpecResidueField s)
    (pullback (f.fiberι s) a)

/-- Relative numerical triviality unfolded: numerical triviality over $`\kappa(s)` on each fibre. -/
theorem relNumericallyTrivial_iff (f : X ⟶ S) (a : LineBundleClass X) :
    RelNumericallyTrivial f a ↔ ∀ s : S, NumericallyTrivial (S.residueField s)
      (f.fiberToSpecResidueField s) (pullback (f.fiberι s) a) :=
  Iff.rfl

/-- The trivial class is relatively numerically trivial. -/
@[simp]
theorem relNumericallyTrivial_one (f : X ⟶ S) : RelNumericallyTrivial f (1 : LineBundleClass X) :=
  fun s ↦ by
    rw [pullback_one]
    exact numericallyTrivial_one _ _

/-- *Pullbacks from the base are relatively numerically trivial*: $`f^* N \equiv_f 0` for every
line-bundle class {lean}`N` on {lean}`S`. Its pullback to each fibre comes from the one-point scheme
$`\operatorname{Spec} \kappa(s)`, whose Picard group is trivial. -/
theorem relNumericallyTrivial_pullback (f : X ⟶ S) (N : LineBundleClass S) :
    RelNumericallyTrivial f (pullback f N) := fun s ↦ by
  have hN : pullback (S.fromSpecResidueField s) N = 1 :=
    eq_one_of_forall_specializes (x := IsLocalRing.closedPoint (S.residueField s))
      (fun y ↦ (Subsingleton.elim (α := PrimeSpectrum (S.residueField s)) y _) ▸ specializes_rfl) _
  rw [pullback_comp, Scheme.Hom.fiber_fac, ← pullback_comp, hN, pullback_one]
  exact numericallyTrivial_one _ _

section Proper

variable {f : X ⟶ S} [IsProper f] {a b : LineBundleClass X}

/-- For proper {lean}`f`, a product of relatively numerically trivial classes is relatively
numerically trivial. -/
theorem RelNumericallyTrivial.mul (ha : RelNumericallyTrivial f a)
    (hb : RelNumericallyTrivial f b) : RelNumericallyTrivial f (a * b) := fun s ↦ by
  rw [pullback_mul]
  exact (ha s).mul (hb s)

/-- For proper {lean}`f`, the inverse of a relatively numerically trivial class is relatively
numerically trivial. -/
theorem RelNumericallyTrivial.inv (ha : RelNumericallyTrivial f a) :
    RelNumericallyTrivial f a⁻¹ := fun s ↦ by
  rw [pullback_inv]
  exact (ha s).inv

/-- For proper {lean}`f`, a class is relatively numerically trivial exactly when its inverse is. -/
@[simp]
theorem relNumericallyTrivial_inv_iff :
    RelNumericallyTrivial f a⁻¹ ↔ RelNumericallyTrivial f a :=
  forall_congr' fun s ↦ by rw [pullback_inv, numericallyTrivial_inv_iff]

variable (f) in
/-- The subgroup $`\operatorname{Pic}^{\tau}(X/S)` of relatively numerically trivial classes for a
proper morphism $`f : X \longrightarrow S`. The quotient by it is the relative numerical group
$`\operatorname{Num}(X/S)`. -/
def relNumericallyTrivialClasses : Subgroup (LineBundleClass X) where
  carrier := {a | RelNumericallyTrivial f a}
  mul_mem' := RelNumericallyTrivial.mul
  one_mem' := relNumericallyTrivial_one f
  inv_mem' := RelNumericallyTrivial.inv

/-- Membership in $`\operatorname{Pic}^{\tau}(X/S)` is relative numerical triviality. -/
@[simp]
theorem mem_relNumericallyTrivialClasses :
    a ∈ relNumericallyTrivialClasses f ↔ RelNumericallyTrivial f a :=
  Iff.rfl

variable (f) in
/-- Every class pulled back from the base lies in $`\operatorname{Pic}^{\tau}(X/S)`. -/
theorem range_pullbackHom_le : (pullbackHom f).range ≤ relNumericallyTrivialClasses f := by
  rintro _ ⟨N, rfl⟩
  rw [pullbackHom_apply, mem_relNumericallyTrivialClasses]
  exact relNumericallyTrivial_pullback f N

end Proper

variable (S) in
/-- For the identity of {lean}`S` every class is relatively numerically trivial:
$`\operatorname{Pic}^{\tau}(S/S) = \operatorname{Pic} S`. -/
@[simp]
theorem relNumericallyTrivialClasses_id : relNumericallyTrivialClasses (𝟙 S) = ⊤ :=
  eq_top_iff.mpr fun N _ ↦ pullback_id N ▸ relNumericallyTrivial_pullback (𝟙 S) N

/-- Relative numerical triviality restricts to closed subschemes: if $`a \equiv_f 0` and
$`j : Z \longrightarrow X` is a closed immersion, then $`j^* a \equiv_{j \gg f} 0`. -/
theorem RelNumericallyTrivial.pullback_of_isClosedImmersion {f : X ⟶ S} (j : Y ⟶ X)
    [IsClosedImmersion j] {a : LineBundleClass X} (ha : RelNumericallyTrivial f a) :
    RelNumericallyTrivial (j ≫ f) (pullback j a) := fun s ↦ by
  rw [pullback_comp, ← Scheme.Hom.fiberCompMap_fiberι, ← pullback_comp,
    ← Scheme.Hom.fiberCompMap_fiberToSpecResidueField]
  exact (ha s).pullback_of_isClosedImmersion (j.fiberCompMap f s)

/-- *Comparison with the absolute notion.* Relative to a structure morphism
$`x : X \longrightarrow \operatorname{Spec} k`, a class is relatively numerically trivial exactly
when it is numerically trivial over {lean}`k`: the fibre of {lean}`x` over the unique point $`s` of
$`\operatorname{Spec} k` is {lean}`X` itself, and $`\kappa(s) = k`. -/
theorem relNumericallyTrivial_iff_numericallyTrivial {k : Type u} [Field k]
    (x : X ⟶ Spec (.of k)) (a : LineBundleClass X) :
    RelNumericallyTrivial x a ↔ NumericallyTrivial k x a := by
  have key (s : Spec (.of k)) :
      NumericallyTrivial ((Spec (.of k)).residueField s) (x.fiberToSpecResidueField s)
        (pullback (x.fiberι s) a) ↔ NumericallyTrivial k x a := by
    obtain ⟨_, _, he⟩ := Spec.exists_algebra_residueField s
    rw [← numericallyTrivial_iff_of_finiteDimensional (k := k), he, ← Scheme.Hom.fiber_fac,
      numericallyTrivial_pullback_iff_of_isIso]
  obtain ⟨s⟩ : Nonempty (Spec (.of k)) := inferInstanceAs (Nonempty (PrimeSpectrum k))
  exact ⟨fun h ↦ (key s).mp (h s), fun h t ↦ (key t).mpr h⟩

/-- Relative to a proper structure morphism $`x : X \longrightarrow \operatorname{Spec} k`, the
subgroup $`\operatorname{Pic}^{\tau}(X/\operatorname{Spec} k)` is the subgroup
$`\operatorname{Pic}^{\tau}(X/k)` of classes numerically trivial over {lean}`k`. -/
theorem relNumericallyTrivialClasses_eq_numericallyTrivialClasses {k : Type u} [Field k]
    (x : X ⟶ Spec (.of k)) [IsProper x] :
    relNumericallyTrivialClasses x = numericallyTrivialClasses k x :=
  Subgroup.ext fun a ↦ relNumericallyTrivial_iff_numericallyTrivial x a

end Relative

end LineBundleClass

namespace projectiveLine

variable (k : Type u) [Field k]

/-- *Numerical triviality on the projective line.* A line-bundle class on $`\mathbb{P}^1_k` is
numerically trivial exactly when it is trivial: $`\mathcal{O}(n)` has degree $`n` on
$`\mathbb{P}^1_k` itself. -/
@[simp]
theorem numericallyTrivial_iff_eq_one (a : LineBundleClass (projectiveLine k)) :
    LineBundleClass.NumericallyTrivial k (projectiveLine k ↘ Spec (.of k)) a ↔ a = 1 := by
  refine ⟨fun ha ↦ ?_, fun ha ↦ ha ▸ LineBundleClass.numericallyTrivial_one k _⟩
  have h := ha.eulerDegree_eq_zero (Scheme.IsCurveOver.topologicalKrullDim_eq_one k)
  apply Additive.ofMul.injective
  apply (picardDegreeEquiv k).injective
  simpa using h

/-- On $`\mathbb{P}^1_k` the subgroup $`\operatorname{Pic}^{\tau}(\mathbb{P}^1_k/k)` of numerically
trivial classes is trivial. -/
@[simp]
theorem numericallyTrivialClasses_eq_bot :
    LineBundleClass.numericallyTrivialClasses k (projectiveLine k ↘ Spec (.of k)) = ⊥ :=
  eq_bot_iff.mpr fun a ha ↦
    (numericallyTrivial_iff_eq_one k a).mp (LineBundleClass.mem_numericallyTrivialClasses.mp ha)

end projectiveLine

end TauCeti.AlgebraicGeometry
