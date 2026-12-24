/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Closed.ModPresheaf
public import TauCeti.Topology.Sheaves.Cech.Cocycle.Class
import TauCeti.Topology.Sets.OpenCover
import scripts.DocRoles

set_option doc.verso true

/-!
# The Čech class of a closed two-form in $`H^1(B; Z^1/\Lambda)`

Let $`B` be a manifold modelled on a finite-dimensional space, $`\Lambda(b) \le T^*_b B` a family of
subgroups of its cotangent spaces, for instance the period lattices of a regular Lagrangian torus
fibration over $`B`, and $`Z^1/\Lambda` the presheaf of closed one-forms modulo $`\Lambda`
({name}`TauCeti.closedFormModPresheaf` applied to J and Λ). A closed two-form $`\eta` has local
primitives $`\alpha i` on the members of an open cover $`(U_i)` of $`B`, and the classes
$`[\alpha j - \alpha i]` form its primitive cocycle ({name}`TauCeti.primitiveCocycle`), whose class
in the Čech cohomology $`H^1(U; Z^1/\Lambda)` of the cover does not depend on the primitives. This
file shows that its image in the Čech cohomology $`H^1(B; Z^1/\Lambda)` of $`B`, the colimit over
all open covers, does not depend on the cover either.

* *The class of $`\eta`.* The class $`[\eta]_{\Lambda} \in H^1(B; Z^1/\Lambda)`
  ({forward}`TauCeti.primitiveCechClass` applied to Λ, η and hη) is the image of the class of the
  primitive cocycle of $`\eta` on any open cover of $`B` carrying local primitives, with any choice
  of primitives ({forward}`TauCeti.toCechCohomology_toHomology_primitiveCocycle`). Two such covers
  have a common refinement by the pairwise intersections, along which the primitive cocycles
  restrict to primitive cocycles ({forward}`TauCeti.cochainsMap₁_primitiveCochain`).
* *Vanishing.* Since $`Z^1/\Lambda` is a sheaf ({name}`TauCeti.formModPresheaf.isSheaf`), the map
  $`H^1(U; Z^1/\Lambda) \to H^1(B; Z^1/\Lambda)` is injective, so $`[\eta]_{\Lambda}` vanishes
  exactly when the primitive cocycle of $`\eta` on one, or any, cover is a coboundary
  ({forward}`TauCeti.primitiveCechClass_eq_zero_iff`).
* *Dependence on $`\eta` and $`\Lambda`.* The class is additive in $`\eta`
  ({forward}`TauCeti.primitiveCechClass_add`, {forward}`TauCeti.primitiveCechClass_zero`,
  {forward}`TauCeti.primitiveCechClass_neg`, {forward}`TauCeti.primitiveCechClass_sub`), depends
  only on the de Rham class of $`\eta`
  ({forward}`TauCeti.primitiveCechClass_eq_of_sub_mem_exactForms`), and is natural in $`\Lambda`:
  for $`\Lambda \le \Lambda'` the map induced by $`Z^1/\Lambda \to Z^1/\Lambda'` sends
  $`[\eta]_{\Lambda}` to $`[\eta]_{\Lambda}'`
  ({forward}`TauCeti.cechCohomology_map_primitiveCechClass`).
* *The map on de Rham cohomology.* Since $`[\eta]_{\Lambda}` only depends on the de Rham class of
  $`\eta` and is additive, it defines an additive map
  $`H^2_{\mathrm{dR}}(B) \to H^1(B; Z^1/\Lambda)` ({forward}`TauCeti.primitiveCechClassHom` applied
  to Λ), natural in $`\Lambda` ({forward}`TauCeti.cechCohomology_map_primitiveCechClassHom`).
* *Injectivity of the Čech–de Rham map.* With $`\Lambda = 0`, $`Z^1/0` is the sheaf $`Z^1` of closed
  one-forms, and $`[\eta]_0 \in H^1(B; Z^1)` vanishes exactly when $`\eta` is exact
  ({forward}`TauCeti.primitiveCechClass_bot_eq_zero_iff`): $`H^2_{\mathrm{dR}}(B) \to H^1(B; Z^1)`
  is injective ({forward}`TauCeti.primitiveCechClassHom_bot_injective`). It is also surjective, so
  an isomorphism, on a σ-compact manifold
  ({name (scope := "TauCeti.Geometry.Manifold.DifferentialForm.Closed.CechDeRham")}`TauCeti.deRhamCohomologyTwoEquivCech`,
  in {module -checked}`TauCeti.Geometry.Manifold.DifferentialForm.Closed.CechDeRham`).

For the pullback of the symplectic form along a section of a regular Lagrangian torus fibration,
with its period lattice, $`[\eta]_{\Lambda}` is Duistermaat's Lagrangian class of the fibration, now
as an element of $`H^1(B; Z^1/\Lambda)`.

## Main definitions

* {forward}`TauCeti.primitiveCechClass` applied to Λ, η and hη: the class of a closed two-form
  $`\eta` in $`H^1(B; Z^1/\Lambda)`.
* {forward}`TauCeti.primitiveCechClassHom` applied to Λ: the induced additive map
  $`H^2_{\mathrm{dR}}(B) \to H^1(B; Z^1/\Lambda)`.

## Main results

* {forward}`TauCeti.toCechCohomology_toHomology_primitiveCocycle`: every cover with local primitives
  computes the class.
* {forward}`TauCeti.primitiveCechClass_eq_zero_iff`: the class vanishes exactly when the primitive
  cocycle on a given cover has zero class in the Čech cohomology of that cover.
* {forward}`TauCeti.primitiveCechClass_bot_eq_zero_iff`: with values in $`Z^1`, the class vanishes
  exactly for exact forms.
* {forward}`TauCeti.cechCohomology_map_primitiveCechClassHom`: the map modulo $`\Lambda'` is the map
  modulo $`\Lambda` followed by the map induced by $`Z^1/\Lambda \to Z^1/\Lambda'`, for
  $`\Lambda \le \Lambda'`.

## References

* J. J. Duistermaat, _On global action-angle coordinates_, Comm. Pure Appl. Math. 33 (1980),
  687–706, Section 2 (the Lagrangian class in $`H^1(B; Z^1/\Lambda)`).
* R. Bott and L. W. Tu, _Differential Forms in Algebraic Topology_, Graduate Texts in Mathematics
  82, Springer, 1982, Section 8 (the Čech–de Rham isomorphism).
* O. Forster, _Lectures on Riemann Surfaces_, Graduate Texts in Mathematics 81, Springer, 1981,
  §12 (degree one Čech cohomology of a sheaf as a colimit over covers).
-/

public section

noncomputable section

open CategoryTheory Opposite TopologicalSpace Filter Set
open scoped ContDiff Manifold Topology

universe u v w

namespace TauCeti

variable {F : Type v} {H : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
  {J : ModelWithCorners ℝ F H} {B : Type u} [TopologicalSpace B] [ChartedSpace H B]
  [IsManifold J ∞ B] (Λ : (b : B) → AddSubgroup (TangentSpace J b →L[ℝ] ℝ))

/-! ### Refining the primitive cocycle -/

section Refinement

variable {Λ} {ι κ : Type w} {U : ι → Opens (TopCat.of B)} {V : κ → Opens (TopCat.of B)}
  {α : ι → SmoothForm J B ℝ 1} {η : SmoothForm J B ℝ 2}
  (hα : ∀ i, ∀ y ∈ U i, (mextDerivₗ J 1 (α i)).val y = η.val y)
  (φ : Limits.FormalCoproduct.mk κ V ⟶ Limits.FormalCoproduct.mk ι U)

include hα in
/-- Local primitives $`\alpha i` of {lean}`η` on the $`U_i` restrict to local primitives
$`\alpha(\varphi(k))` on the members {lean}`V k` of a refinement {lean}`φ`. -/
theorem mextDerivₗ_apply_eq_of_refinement :
    ∀ k, ∀ y ∈ V k, (mextDerivₗ J 1 (α (φ.f k))).val y = η.val y :=
  fun k y hy ↦ hα (φ.f k) y (leOfHom (φ.φ k) hy)

variable (Λ)

/-- *The primitive cochain is natural under refinement*: restricted along a refinement {lean}`φ`,
the primitive cochain of the primitives $`\alpha i` is the primitive cochain of the primitives
$`\alpha(\varphi(k))`. -/
@[simp]
theorem cochainsMap₁_primitiveCochain :
    Topology.CechOne.cochainsMap₁ φ (primitiveCochain Λ U α η hα) =
      primitiveCochain Λ V (fun k ↦ α (φ.f k)) η (mextDerivₗ_apply_eq_of_refinement hα φ) :=
  funext fun k ↦ funext fun l ↦ formModPresheaf.ext fun y ↦ by
    rw [Topology.CechOne.cochainsMap₁_apply, formModPresheaf_map_apply,
      primitiveCochain_apply, primitiveCochain_apply]

/-- The primitive cocycle is natural under refinement. -/
@[simp]
theorem cocyclesMap₁_primitiveCocycle :
    Topology.CechOne.cocyclesMap₁ φ (primitiveCocycle Λ hα) =
      primitiveCocycle Λ (mextDerivₗ_apply_eq_of_refinement hα φ) :=
  Subtype.ext <| by
    rw [Topology.CechOne.cocyclesMap₁_apply_coe, coe_primitiveCocycle, coe_primitiveCocycle,
      cochainsMap₁_primitiveCochain]

end Refinement

/-! ### The class in the Čech cohomology of $`B` -/

section Class

variable {Λ} {η η' : SmoothForm J B ℝ 2}

/-- Two open covers with local primitives of the same two-form {lean}`η` give the same class in
$`H^1(B; Z^1/\Lambda)`: both restrict to the cover by the pairwise intersections, where the
restricted primitive cocycles have the same class. -/
private theorem toCechCohomology_toHomology_primitiveCocycle_eq {ι κ : Type u}
    {U : ι → Opens (TopCat.of B)} {V : κ → Opens (TopCat.of B)} (hU : IsOpenCover U)
    (hV : IsOpenCover V) {α : ι → SmoothForm J B ℝ 1} {β : κ → SmoothForm J B ℝ 1}
    (hα : ∀ i, ∀ y ∈ U i, (mextDerivₗ J 1 (α i)).val y = η.val y)
    (hβ : ∀ k, ∀ y ∈ V k, (mextDerivₗ J 1 (β k)).val y = η.val y) :
    (Topology.toCechCohomology (ModuleCat.{max u v} ℤ) 1 U hU).app (closedFormModPresheaf J Λ)
        (Topology.CechOne.toHomology _ U (primitiveCocycle Λ hα)) =
      (Topology.toCechCohomology (ModuleCat.{max u v} ℤ) 1 V hV).app (closedFormModPresheaf J Λ)
        (Topology.CechOne.toHomology _ V (primitiveCocycle Λ hβ)) :=
  Topology.CechOne.toCechCohomology_toHomology_eq_of_toHomology_inf_eq hU hV <| by
    rw [cocyclesMap₁_primitiveCocycle, cocyclesMap₁_primitiveCocycle,
      toHomology_primitiveCocycle_eq]

variable [FiniteDimensional ℝ F] [T2Space B]

variable (Λ) in
/-- *The class of a closed two-form {lean}`η` in $`H^1(B; Z^1/\Lambda)`*: the image in the Čech
cohomology of {lean}`B` of the class of the primitive cocycle $`[\alpha j - \alpha i]` of local
primitives $`\alpha i` of {lean}`η` on an open cover of {lean}`B`. Every such cover and every choice
of primitives give this class ({forward}`TauCeti.toCechCohomology_toHomology_primitiveCocycle`). -/
def primitiveCechClass (η : SmoothForm J B ℝ 2) (hη : η.IsClosed) :
    (Topology.cechCohomology (TopCat.of B) (ModuleCat.{max u v} ℤ) 1).obj
      (closedFormModPresheaf J Λ) :=
  (Topology.toCechCohomology (ModuleCat.{max u v} ℤ) 1 (exists_isOpenCover_primitive hη).choose
      (exists_isOpenCover_primitive hη).choose_spec.choose_spec.1).app _
    (Topology.CechOne.toHomology _ _
      (primitiveCocycle Λ (exists_isOpenCover_primitive hη).choose_spec.choose_spec.2))

variable (Λ) in
/-- *Every cover computes the class.* For local primitives $`\alpha i` of a closed two-form
{lean}`η` on an open cover $`(U_i)` of {lean}`B`, the image of the class of their primitive cocycle
in $`H^1(B; Z^1/\Lambda)` is the class of {lean}`η`. -/
theorem toCechCohomology_toHomology_primitiveCocycle {ι : Type u} {U : ι → Opens (TopCat.of B)}
    (hU : IsOpenCover U) {α : ι → SmoothForm J B ℝ 1}
    (hα : ∀ i, ∀ y ∈ U i, (mextDerivₗ J 1 (α i)).val y = η.val y) (hη : η.IsClosed) :
    (Topology.toCechCohomology (ModuleCat.{max u v} ℤ) 1 U hU).app (closedFormModPresheaf J Λ)
        (Topology.CechOne.toHomology _ U (primitiveCocycle Λ hα)) =
      primitiveCechClass Λ η hη :=
  toCechCohomology_toHomology_primitiveCocycle_eq hU _ hα _

/-- *The class vanishes exactly when the primitive cocycle is a coboundary*, on any open cover
carrying local primitives: since $`Z^1/\Lambda` is a sheaf,
$`H^1(U; Z^1/\Lambda) \to H^1(B; Z^1/\Lambda)` is injective. -/
theorem primitiveCechClass_eq_zero_iff {ι : Type u} {U : ι → Opens (TopCat.of B)}
    (hU : IsOpenCover U) {α : ι → SmoothForm J B ℝ 1}
    (hα : ∀ i, ∀ y ∈ U i, (mextDerivₗ J 1 (α i)).val y = η.val y) (hη : η.IsClosed) :
    primitiveCechClass Λ η hη = 0 ↔
      Topology.CechOne.toHomology (closedFormModPresheaf J Λ) U (primitiveCocycle Λ hα) = 0 := by
  rw [← toCechCohomology_toHomology_primitiveCocycle Λ hU hα hη,
    Topology.CechOne.toHomology_eq_zero_iff]
  exact Topology.CechOne.toCechCohomology_toHomology_eq_zero_iff
    (closedFormModSheaf J Λ) hU (primitiveCocycle Λ hα)

/-- Two closed two-forms have local primitives on a common open cover of {lean}`B`, the cover by the
intersections of neighbourhoods carrying primitives of each. -/
private theorem exists_primitiveCover₂ (hη : η.IsClosed) (hη' : η'.IsClosed) :
    ∃ (U : B × B → Opens (TopCat.of B)) (α α' : B × B → SmoothForm J B ℝ 1), IsOpenCover U ∧
      (∀ p, ∀ y ∈ U p, (mextDerivₗ J 1 (α p)).val y = η.val y) ∧
        ∀ p, ∀ y ∈ U p, (mextDerivₗ J 1 (α' p)).val y = η'.val y := by
  obtain ⟨U, α, hU, hα⟩ := exists_isOpenCover_primitive hη
  obtain ⟨U', α', hU', hα'⟩ := exists_isOpenCover_primitive hη'
  exact ⟨fun p ↦ U p.1 ⊓ U' p.2, fun p ↦ α p.1, fun p ↦ α' p.2, hU.inf hU',
    fun p y hy ↦ hα p.1 y hy.1, fun p y hy ↦ hα' p.2 y hy.2⟩

variable (Λ) in
/-- *The class is additive* in the closed two-form. -/
theorem primitiveCechClass_add (hη : η.IsClosed) (hη' : η'.IsClosed) :
    primitiveCechClass Λ (η + η') (hη.add hη') =
      primitiveCechClass Λ η hη + primitiveCechClass Λ η' hη' := by
  obtain ⟨U, α, α', hU, hα, hα'⟩ := exists_primitiveCover₂ hη hη'
  rw [← toCechCohomology_toHomology_primitiveCocycle Λ hU hα hη,
    ← toCechCohomology_toHomology_primitiveCocycle Λ hU hα' hη',
    ← toCechCohomology_toHomology_primitiveCocycle Λ hU (mextDerivₗ_add_eq_on_cover hα hα'),
    toHomology_primitiveCocycle_add, map_add]

variable (Λ) in
/-- *The class only depends on the de Rham class* of the closed two-form. -/
theorem primitiveCechClass_eq_of_sub_mem_exactForms (hη : η.IsClosed) (hη' : η'.IsClosed)
    (h : η' - η ∈ exactForms J B 2) :
    primitiveCechClass Λ η' hη' = primitiveCechClass Λ η hη := by
  obtain ⟨U, α, α', hU, hα, hα'⟩ := exists_primitiveCover₂ hη hη'
  rw [← toCechCohomology_toHomology_primitiveCocycle Λ hU hα hη,
    ← toCechCohomology_toHomology_primitiveCocycle Λ hU hα' hη',
    toHomology_primitiveCocycle_eq_of_sub_mem_exactForms Λ hα hα' h]

variable (Λ) in
/-- *The class of an exact two-form vanishes.* -/
theorem primitiveCechClass_eq_zero_of_mem_exactForms (hη : η.IsClosed)
    (h : η ∈ exactForms J B 2) : primitiveCechClass Λ η hη = 0 := by
  obtain ⟨U, α, hU, hα⟩ := exists_isOpenCover_primitive hη
  rw [primitiveCechClass_eq_zero_iff hU hα]
  exact toHomology_primitiveCocycle_eq_zero_of_mem_exactForms Λ hα h

variable (Λ) in
/-- The class of the zero two-form vanishes. -/
@[simp]
theorem primitiveCechClass_zero :
    primitiveCechClass Λ (0 : SmoothForm J B ℝ 2) SmoothForm.isClosed_zero = 0 :=
  primitiveCechClass_eq_zero_of_mem_exactForms Λ _ (zero_mem _)

variable (Λ) in
/-- The class of $`-\eta` is the negative of the class of {lean}`η`. -/
theorem primitiveCechClass_neg (hη : η.IsClosed) :
    primitiveCechClass Λ (-η) hη.neg = -primitiveCechClass Λ η hη := by
  refine eq_neg_of_add_eq_zero_left ?_
  rw [← primitiveCechClass_add]
  exact primitiveCechClass_eq_zero_of_mem_exactForms Λ _
    (by rw [neg_add_cancel]; exact zero_mem _)

variable (Λ) in
/-- The class of $`\eta - \eta'` is the difference of the classes. -/
theorem primitiveCechClass_sub (hη : η.IsClosed) (hη' : η'.IsClosed) :
    primitiveCechClass Λ (η - η') (hη.sub hη') =
      primitiveCechClass Λ η hη - primitiveCechClass Λ η' hη' := by
  rw [eq_sub_iff_add_eq, ← primitiveCechClass_add]
  exact primitiveCechClass_eq_of_sub_mem_exactForms Λ _ _
    (by rw [sub_add_cancel, sub_self]; exact zero_mem _)

variable (Λ) in
/-- *The class is natural in the subgroups.* For $`\Lambda \le \Lambda'`, the map
$`H^1(B; Z^1/\Lambda) \to H^1(B; Z^1/\Lambda')` induced by $`Z^1/\Lambda \to Z^1/\Lambda'` sends the
class of {lean}`η` modulo {lean}`Λ` to its class modulo {lean}`Λ'`. For $`\Lambda = 0`: the class
modulo {lean}`Λ'` is the image of the class of {lean}`η` in $`H^1(B; Z^1)`. -/
theorem cechCohomology_map_primitiveCechClass
    {Λ' : (b : B) → AddSubgroup (TangentSpace J b →L[ℝ] ℝ)} (hΛ : ∀ b, Λ b ≤ Λ' b)
    (hη : η.IsClosed) :
    (Topology.cechCohomology (TopCat.of B) (ModuleCat.{max u v} ℤ) 1).map
        (formModPresheafMap J (closedAtForms J 1) hΛ) (primitiveCechClass Λ η hη) =
      primitiveCechClass Λ' η hη := by
  obtain ⟨U, α, hU, hα⟩ := exists_isOpenCover_primitive hη
  rw [← toCechCohomology_toHomology_primitiveCocycle Λ hU hα hη,
    ← toCechCohomology_toHomology_primitiveCocycle Λ' hU hα hη,
    ← homologyMap_toHomology_primitiveCocycle hΛ hα, ← ConcreteCategory.comp_apply,
    ← ConcreteCategory.comp_apply]
  -- the structure maps of a cover are natural in the presheaf
  exact ConcreteCategory.congr_hom
    ((Topology.toCechCohomology (ModuleCat.{max u v} ℤ) 1 U _).naturality _).symm _

variable (J) in
/-- *Injectivity of the Čech–de Rham map in degree two.* The class of a closed two-form {lean}`η` in
the Čech cohomology $`H^1(B; Z^1)` of {lean}`B` with values in the sheaf $`Z^1` of closed one-forms
vanishes exactly when {lean}`η` is exact. -/
theorem primitiveCechClass_bot_eq_zero_iff (hη : η.IsClosed) :
    primitiveCechClass (fun _ ↦ ⊥) η hη = 0 ↔ η ∈ exactForms J B 2 := by
  obtain ⟨U, α, hU, hα⟩ := exists_isOpenCover_primitive hη
  rw [primitiveCechClass_eq_zero_iff hU hα]
  exact toHomology_primitiveCocycle_bot_eq_zero_iff J hU.exists_mem hα

end Class

/-! ### The class map on de Rham cohomology -/

section DeRham

variable [FiniteDimensional ℝ F] [T2Space B]

/-- *The class map on de Rham cohomology* $`H^2_{\mathrm{dR}}(B) \to H^1(B; Z^1/\Lambda)`: the class
of a closed two-form $`\eta` goes to the class $`[\eta]_{\Lambda}` of its primitive cocycle
({forward}`TauCeti.primitiveCechClassHom_mk`). For $`\Lambda = 0` it is an isomorphism onto
$`H^1(B; Z^1)` on a σ-compact manifold
({name (scope := "TauCeti.Geometry.Manifold.DifferentialForm.Closed.CechDeRham")}`TauCeti.deRhamCohomologyTwoEquivCech`),
and for every {lean}`Λ` it is that isomorphism followed by the map induced by $`Z^1 \to Z^1/\Lambda`
({forward}`TauCeti.cechCohomology_map_primitiveCechClassHom`). -/
def primitiveCechClassHom :
    deRhamCohomology J B 2 →+
      (Topology.cechCohomology (TopCat.of B) (ModuleCat.{max u v} ℤ) 1).obj
        (closedFormModPresheaf J Λ) :=
  (deRhamCohomology.mk J (M := B) 2).toAddMonoidHom.liftOfSurjective (G₁ := closedForms J B 2)
    (deRhamCohomology.mk_surjective J 2)
    -- the additive structure of the domain is passed explicitly: the one found by instance search
    -- on the submodule `closedForms` does not unify with the group structure `liftOfSurjective`
    -- expects, as `closedForms` is not exposed
    ⟨@AddMonoidHom.mk' _ _ _ AddMonoid.toAddZeroClass
      (fun φ ↦ primitiveCechClass Λ φ.val (SmoothForm.mem_closedForms_iff_isClosed.1 φ.property))
      fun _ _ ↦ primitiveCechClass_add Λ _ _, fun φ hφ ↦ by
        rw [AddMonoidHom.mem_ker, LinearMap.toAddMonoidHom_coe,
          deRhamCohomology.mk_eq_zero_iff] at hφ
        exact primitiveCechClass_eq_zero_of_mem_exactForms Λ
          (SmoothForm.mem_closedForms_iff_isClosed.1 φ.property) hφ⟩

/-- The class map sends the de Rham class of a closed two-form $`\eta` to $`[\eta]_{\Lambda}`. -/
@[simp]
theorem primitiveCechClassHom_mk (φ : closedForms J B 2) :
    primitiveCechClassHom Λ (deRhamCohomology.mk J 2 φ) =
      primitiveCechClass Λ φ.val (SmoothForm.mem_closedForms_iff_isClosed.1 φ.property) :=
  AddMonoidHom.liftOfRightInverse_comp_apply _ _ _ _ φ

/-- *The class map is natural in the subgroups.* For $`\Lambda \le \Lambda'`, the map
$`H^1(B; Z^1/\Lambda) \to H^1(B; Z^1/\Lambda')` induced by $`Z^1/\Lambda \to Z^1/\Lambda'` sends the
image of a de Rham class modulo {lean}`Λ` to its image modulo {lean}`Λ'`. For $`\Lambda = 0`: the
class map modulo {lean}`Λ'` factors through $`H^1(B; Z^1)`. -/
theorem cechCohomology_map_primitiveCechClassHom
    {Λ' : (b : B) → AddSubgroup (TangentSpace J b →L[ℝ] ℝ)} (hΛ : ∀ b, Λ b ≤ Λ' b)
    (c : deRhamCohomology J B 2) :
    (Topology.cechCohomology (TopCat.of B) (ModuleCat.{max u v} ℤ) 1).map
        (formModPresheafMap J (closedAtForms J 1) hΛ) (primitiveCechClassHom Λ c) =
      primitiveCechClassHom Λ' c := by
  obtain ⟨φ, rfl⟩ := deRhamCohomology.mk_surjective J 2 c
  rw [primitiveCechClassHom_mk, primitiveCechClassHom_mk,
    cechCohomology_map_primitiveCechClass Λ hΛ]

variable (J) in
/-- *The Čech–de Rham map is injective in degree two*: a de Rham class of degree two whose class
in $`H^1(B; Z^1)` vanishes is zero. -/
theorem primitiveCechClassHom_bot_injective :
    Function.Injective (primitiveCechClassHom (J := J) (B := B) fun _ ↦ ⊥) := by
  refine (injective_iff_map_eq_zero _).2 fun c hc ↦ ?_
  obtain ⟨φ, rfl⟩ := deRhamCohomology.mk_surjective J 2 c
  rw [primitiveCechClassHom_mk, primitiveCechClass_bot_eq_zero_iff] at hc
  rwa [deRhamCohomology.mk_eq_zero_iff]

end DeRham

end TauCeti
