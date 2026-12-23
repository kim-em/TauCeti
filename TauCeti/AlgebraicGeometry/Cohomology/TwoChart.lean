/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.Module.Opens
import scripts.DocRoles

set_option doc.verso true

/-!
# The two-chart kernel and cokernel description of cohomology

Let $`M` be a sheaf of modules on a scheme $`X` and $`U`, $`V` two open subsets. The ordered
difference of restrictions

$`d \colon H^0(U, M) \boxplus H^0(V, M) \longrightarrow H^0(U \sqcap V, M)`,
$`d(a, b) = a|_{U \sqcap V} - b|_{U \sqcap V}`

({forward}`AlgebraicGeometry.Scheme.Modules.twoChartDifferential`) computes the cohomology of
$`U \sqcup V` in degrees zero and one:

* the pair of restrictions $`H^0(U \sqcup V, M) \longrightarrow H^0(U, M) \boxplus H^0(V, M)` is a
  kernel of $`d`, for every sheaf of modules $`M`
  ({forward}`AlgebraicGeometry.Scheme.Modules.isLimitTwoChartRestriction`);
* if $`H^1(U, M)` and $`H^1(V, M)` vanish, the Mayer–Vietoris connecting map
  $`H^0(U \sqcap V, M) \longrightarrow H^1(U \sqcup V, M)` exhibits $`H^1(U \sqcup V, M)` as a
  cokernel of $`d` ({forward}`AlgebraicGeometry.Scheme.Modules.twoChartCokernelIso`). For
  quasi-coherent $`M` and affine $`U` and $`V` this is the isomorphism of
  {forward}`AlgebraicGeometry.Scheme.Modules.twoChart_cohomologyOne`, the unique one compatible with
  the connecting map. No hypothesis on $`U \sqcap V` is needed.

Both identifications are natural in $`M`. Applied to multiplication by a global function, this
naturality says that they respect the action of $`\Gamma(X, \top)`. Exchanging $`U` and $`V` changes
the sign of $`d` ({forward}`AlgebraicGeometry.Scheme.Modules.twoChartDifferential_swap`).

This is the categorical form, in {name}`AddCommGrpCat`, of the module quotient computation
{name (scope := "TauCeti.AlgebraicGeometry.Cohomology.SectionsQuotient.Linear")}`TauCeti.AlgebraicGeometry.sectionsQuotientLinearEquivCohomologyOne`,
which reads $`H^0` as sections. It is the form in which first cohomology of a scheme covered by two
affine opens is computed from explicit rings of chart functions.

## References

* The Stacks Project, Lemma 30.2.2 (Tag 01XB): quasi-coherent sheaves on affine schemes have no
  higher cohomology.
* The Stacks Project, Lemma 30.2.6 (Tag 01XD): the Čech complex of an affine open cover computes
  quasi-coherent cohomology.
-/

public section

noncomputable section

open CategoryTheory Limits TopologicalSpace AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules

namespace AlgebraicGeometry.Scheme.Modules

universe u

variable {X : Scheme.{u}} (M : X.Modules) (U V : X.Opens)

/-! ### The differential and the pair of restrictions -/

/-- The ordered difference of restrictions
$`H^0(U, M) \boxplus H^0(V, M) \longrightarrow H^0(U \sqcap V, M)`,
$`(a, b) \mapsto a|_{U \sqcap V} - b|_{U \sqcap V}`: the second summand carries the minus sign. -/
def twoChartDifferential :
    cohomologyOn M 0 U ⊞ cohomologyOn M 0 V ⟶ cohomologyOn M 0 (U ⊓ V) :=
  biprod.desc (cohomologyOnRes M 0 (inf_le_left : U ⊓ V ≤ U))
    (-cohomologyOnRes M 0 (inf_le_right : U ⊓ V ≤ V))

/-- On the first summand, the two-chart differential is restriction to the overlap. -/
@[reassoc (attr := simp)]
lemma inl_twoChartDifferential :
    biprod.inl ≫ twoChartDifferential M U V = cohomologyOnRes M 0 inf_le_left :=
  biprod.inl_desc _ _

/-- On the second summand, the two-chart differential is minus restriction to the overlap. -/
@[reassoc (attr := simp)]
lemma inr_twoChartDifferential :
    biprod.inr ≫ twoChartDifferential M U V = -cohomologyOnRes M 0 inf_le_right :=
  biprod.inr_desc _ _

/-- The pair of restrictions $`H^0(U \sqcup V, M) \longrightarrow H^0(U, M) \boxplus H^0(V, M)` to
the two charts: the first arrow of the Mayer–Vietoris sequence in degree zero, written with
{name}`cohomologyOnRes`. -/
def twoChartRestriction :
    cohomologyOn M 0 (U ⊔ V) ⟶ cohomologyOn M 0 U ⊞ cohomologyOn M 0 V :=
  biprod.lift (cohomologyOnRes M 0 (le_sup_left : U ≤ U ⊔ V))
    (cohomologyOnRes M 0 (le_sup_right : V ≤ U ⊔ V))

/-- The first component of the pair of restrictions is restriction to {lean}`U`. -/
@[reassoc (attr := simp)]
lemma twoChartRestriction_fst :
    twoChartRestriction M U V ≫ biprod.fst = cohomologyOnRes M 0 le_sup_left :=
  biprod.lift_fst _ _

/-- The second component of the pair of restrictions is restriction to {lean}`V`. -/
@[reassoc (attr := simp)]
lemma twoChartRestriction_snd :
    twoChartRestriction M U V ≫ biprod.snd = cohomologyOnRes M 0 le_sup_right :=
  biprod.lift_snd _ _

/-- Restricting a section on $`U \sqcup V` to the two charts gives a pair with zero difference. -/
@[reassoc (attr := simp)]
lemma twoChartRestriction_twoChartDifferential :
    twoChartRestriction M U V ≫ twoChartDifferential M U V = 0 :=
  -- These are the first two arrows of the Mayer–Vietoris sequence (`mayerVietorisSequence_def`).
  (mayerVietorisSequence_exact M U V 0 1 rfl).toIsComplex.zero 0

/-- A difference of restrictions has zero Mayer–Vietoris connecting class. -/
@[reassoc (attr := simp)]
lemma twoChartDifferential_mayerVietorisδ :
    twoChartDifferential M U V ≫ mayerVietorisδ M U V 0 1 rfl = 0 :=
  -- These are the second and third arrows of the Mayer–Vietoris sequence
  -- (`mayerVietorisSequence_def`).
  (mayerVietorisSequence_exact M U V 0 1 rfl).toIsComplex.zero 1

/-- The Mayer–Vietoris sequence is exact at $`H^0(U, M) \boxplus H^0(V, M)`: pairs of sections with
zero difference are restrictions of sections on $`U \sqcup V`. -/
lemma exact_twoChartRestriction_twoChartDifferential :
    (ShortComplex.mk _ _ (twoChartRestriction_twoChartDifferential M U V)).Exact :=
  -- The short complex is the one of the sequence at its first object (`mayerVietorisSequence_def`).
  (mayerVietorisSequence_exact M U V 0 1 rfl).exact 0

/-- The Mayer–Vietoris sequence is exact at $`H^0(U \sqcap V, M)`: the sections on the overlap with
zero connecting class are the differences of restrictions. -/
lemma exact_twoChartDifferential_mayerVietorisδ :
    (ShortComplex.mk _ _ (twoChartDifferential_mayerVietorisδ M U V)).Exact :=
  -- The short complex is the one of the sequence at its second object
  -- (`mayerVietorisSequence_def`).
  (mayerVietorisSequence_exact M U V 0 1 rfl).exact 1

/-- A section on $`U \sqcup V` is determined by its restrictions to {lean}`U` and {lean}`V`. -/
instance mono_twoChartRestriction : Mono (twoChartRestriction M U V) := by
  refine (AddCommGrpCat.mono_iff_injective _).mpr fun x y h ↦
    mayerVietorisToProdLinear_zero_injective M U V ?_
  rw [mayerVietorisToProdLinear_apply, mayerVietorisToProdLinear_apply, Prod.mk.injEq]
  constructor
  · simpa only [← ConcreteCategory.comp_apply, twoChartRestriction_fst] using
      congrArg (ConcreteCategory.hom (biprod.fst (X := cohomologyOn M 0 U)
        (Y := cohomologyOn M 0 V))) h
  · simpa only [← ConcreteCategory.comp_apply, twoChartRestriction_snd] using
      congrArg (ConcreteCategory.hom (biprod.snd (X := cohomologyOn M 0 U)
        (Y := cohomologyOn M 0 V))) h

/-! ### Degree zero: the kernel -/

/-- *Degree zero.* The pair of restrictions exhibits $`H^0(U \sqcup V, M)` as a kernel of the
two-chart differential. This holds for every sheaf of modules {lean}`M` and every pair of opens. -/
def isLimitTwoChartRestriction :
    IsLimit (KernelFork.ofι (twoChartRestriction M U V)
      (twoChartRestriction_twoChartDifferential M U V)) :=
  (exact_twoChartRestriction_twoChartDifferential M U V).fIsKernel

/-! ### Degree one: the cokernel -/

variable {M U V}

/-- *Degree one.* If $`H^1(U, M)` and $`H^1(V, M)` vanish, then $`H^1(U \sqcup V, M)` is the
cokernel of the two-chart differential, through the Mayer–Vietoris connecting map
({forward}`π_twoChartCokernelIso_hom`). -/
def twoChartCokernelIso (hU : Subsingleton (cohomologyOn M 1 U))
    (hV : Subsingleton (cohomologyOn M 1 V)) :
    cokernel (twoChartDifferential M U V) ≅ cohomologyOn M 1 (U ⊔ V) :=
  have := epi_mayerVietorisδ M U V 0 hU hV
  (cokernelIsCokernel _).coconePointUniqueUpToIso
    (exact_twoChartDifferential_mayerVietorisδ M U V).gIsCokernel

/-- The identification of the cokernel of the two-chart differential with $`H^1(U \sqcup V, M)`
sends the class of a section on the overlap to its Mayer–Vietoris connecting class. -/
@[reassoc (attr := simp)]
lemma π_twoChartCokernelIso_hom (hU : Subsingleton (cohomologyOn M 1 U))
    (hV : Subsingleton (cohomologyOn M 1 V)) :
    cokernel.π (twoChartDifferential M U V) ≫ (twoChartCokernelIso hU hV).hom =
      mayerVietorisδ M U V 0 1 rfl :=
  have := epi_mayerVietorisδ M U V 0 hU hV
  (cokernelIsCokernel _).comp_coconePointUniqueUpToIso_hom _ WalkingParallelPair.one

/-- The inverse identification sends the connecting class of a section on the overlap to its class
in the cokernel. -/
@[reassoc (attr := simp)]
lemma mayerVietorisδ_twoChartCokernelIso_inv (hU : Subsingleton (cohomologyOn M 1 U))
    (hV : Subsingleton (cohomologyOn M 1 V)) :
    mayerVietorisδ M U V 0 1 rfl ≫ (twoChartCokernelIso hU hV).inv =
      cokernel.π (twoChartDifferential M U V) := by
  rw [← π_twoChartCokernelIso_hom hU hV, Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- An isomorphism out of the cokernel of the two-chart differential that is compatible with the
Mayer–Vietoris connecting map is {name}`twoChartCokernelIso`. -/
lemma eq_twoChartCokernelIso (hU : Subsingleton (cohomologyOn M 1 U))
    (hV : Subsingleton (cohomologyOn M 1 V))
    (e : cokernel (twoChartDifferential M U V) ≅ cohomologyOn M 1 (U ⊔ V))
    (he : cokernel.π (twoChartDifferential M U V) ≫ e.hom = mayerVietorisδ M U V 0 1 rfl) :
    e = twoChartCokernelIso hU hV :=
  Iso.ext (coequalizer.hom_ext (he.trans (π_twoChartCokernelIso_hom hU hV).symm))

variable (M) in
/-- *The two-chart description of first cohomology.* For a quasi-coherent sheaf of modules {lean}`M`
and two affine opens {lean}`U` and {lean}`V`, $`H^1(U \sqcup V, M)` is the cokernel of the two-chart
differential: there is exactly one isomorphism from the cokernel to $`H^1(U \sqcup V, M)` whose
composite with the cokernel projection is the Mayer–Vietoris connecting map. The intersection
$`U \sqcap V` need not be affine. -/
theorem twoChart_cohomologyOne [M.IsQuasicoherent] (hU : IsAffineOpen U) (hV : IsAffineOpen V) :
    ∃! e : cokernel (twoChartDifferential M U V) ≅ cohomologyOn M 1 (U ⊔ V),
      cokernel.π (twoChartDifferential M U V) ≫ e.hom = mayerVietorisδ M U V 0 1 rfl :=
  have hU' := subsingleton_cohomologyOn_succ_of_isAffineOpen M hU 0
  have hV' := subsingleton_cohomologyOn_succ_of_isAffineOpen M hV 0
  ⟨twoChartCokernelIso hU' hV', π_twoChartCokernelIso_hom hU' hV',
    fun e he ↦ eq_twoChartCokernelIso hU' hV' e he⟩

/-! ### Naturality in the coefficients -/

section Naturality

variable {N : X.Modules} (f : M ⟶ N)

variable (U V) in
/-- The two-chart differential is natural in the coefficient sheaf. -/
@[reassoc]
lemma twoChartDifferential_naturality :
    twoChartDifferential M U V ≫ cohomologyOnMap f 0 (U ⊓ V) =
      biprod.map (cohomologyOnMap f 0 U) (cohomologyOnMap f 0 V) ≫
        twoChartDifferential N U V := by
  apply biprod.hom_ext' <;> simp

variable (U V) in
/-- The pair of restrictions is natural in the coefficient sheaf. -/
@[reassoc]
lemma twoChartRestriction_naturality :
    twoChartRestriction M U V ≫ biprod.map (cohomologyOnMap f 0 U) (cohomologyOnMap f 0 V) =
      cohomologyOnMap f 0 (U ⊔ V) ≫ twoChartRestriction N U V := by
  apply biprod.hom_ext <;> simp

/-- The identification of the cokernel of the two-chart differential with $`H^1(U \sqcup V, M)` is
natural in the coefficient sheaf: the map of cokernels induced by {lean}`f` corresponds to the map
induced by {lean}`f` on $`H^1(U \sqcup V, -)`. For {lean}`f` the multiplication by a global function
$`r`, both maps are multiplication by $`r`, so the identification is compatible with the action of
$`\Gamma(X, \top)`. -/
@[reassoc]
lemma twoChartCokernelIso_naturality (hUM : Subsingleton (cohomologyOn M 1 U))
    (hVM : Subsingleton (cohomologyOn M 1 V)) (hUN : Subsingleton (cohomologyOn N 1 U))
    (hVN : Subsingleton (cohomologyOn N 1 V)) :
    cokernel.map _ _ _ _ (twoChartDifferential_naturality U V f).symm ≫
        (twoChartCokernelIso hUN hVN).hom =
      (twoChartCokernelIso hUM hVM).hom ≫ cohomologyOnMap f 1 (U ⊔ V) := by
  refine coequalizer.hom_ext ?_
  rw [cokernel.π_desc_assoc, Category.assoc, π_twoChartCokernelIso_hom,
    π_twoChartCokernelIso_hom_assoc]
  ext x
  exact (cohomologyOnMap_mayerVietorisδ U V f 0 1 rfl x).symm

end Naturality

/-! ### Exchanging the charts -/

variable (M U V) in
/-- Exchanging the two charts changes the sign of the two-chart differential: reading
$`H^0(V, M) \boxplus H^0(U, M)` as $`H^0(U, M) \boxplus H^0(V, M)` and $`V \sqcap U` as
$`U \sqcap V`, the differential for the order {lean}`V`, {lean}`U` is minus the differential for the
order {lean}`U`, {lean}`V`. -/
lemma twoChartDifferential_swap :
    (biprod.braiding _ _).hom ≫ twoChartDifferential M V U ≫
        cohomologyOnRes M 0 (inf_comm U V).le =
      -twoChartDifferential M U V := by
  apply biprod.hom_ext' <;> simp [← biprod.braiding'_eq_braiding]

end AlgebraicGeometry.Scheme.Modules
