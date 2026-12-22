/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FiniteHopfModuleCat.Trace
public import TauCeti.CategoryTheory.Monoidal.Pivotal.LeftDual
import scripts.DocRoles

set_option doc.verso true

/-!
# The trivial-pivot spherical structure for cocommutative Hopf algebras

Let $`H` be a cocommutative Hopf algebra over a field $`k` (such as a group algebra $`k[G]` or a
universal enveloping algebra $`U(\mathfrak{g})`). Its antipode $`S` satisfies $`S^2 = id`
({name}`TauCeti.HopfAlgebra.antipode_antipode_of_isCocomm`), so the unit $`1 : H` is a group-like
element implementing $`S^2` by conjugation. Specializing the generic Hopf-module pivotal and trace
constructions of {module}`TauCeti.Algebra.Category.FiniteHopfModuleCat.Pivotal` and
{module}`TauCeti.Algebra.Category.FiniteHopfModuleCat.Trace` over
$`\operatorname{cocommRigidCategory}(k, H)` (from
{module}`TauCeti.Algebra.Category.FiniteHopfModuleCat.Rigid`) therefore equips
{name (full := TauCeti.FiniteHopfModuleCat)}`FiniteHopfModuleCat` over $`k` and $`H` with:

* {forward (full := TauCeti.FiniteHopfModuleCat.trivialPivotalCategory)}`trivialPivotalCategory` for
  $`k` and $`H`: the pivotal structure associated to the group-like pivot $`1 : H^x`, whose
  components $`M \cong M^{\vee\vee}` are the untwisted double-dual evaluation maps
  $`m \mapsto (\varphi \mapsto \varphi m)`, and whose induced comparison
  $`\operatorname{leftDualIsoRightDual}(M) : {}^{\vee}M \cong M^{\vee}` is
  {name (full := TauCeti.FiniteHopfModuleCat.leftDualIsoDual)}`leftDualIsoDual`;
* {forward (full := TauCeti.FiniteHopfModuleCat.trivialSphericalCategory)}`trivialSphericalCategory`
  for $`k` and $`H`: sphericality of
  {forward (full := TauCeti.FiniteHopfModuleCat.trivialPivotalCategory)}`trivialPivotalCategory` for
  $`k` and $`H`, with categorical trace equal to the $`k`-linear trace and quantum dimension equal
  to {name}`Module.finrank` of $`M` over $`k`.

Because a cocommutative Hopf algebra can admit other group-like central elements $`g` implementing
$`S^2 = id` (for instance central elements of $`G` in $`k[G]`),
{forward (full := TauCeti.FiniteHopfModuleCat.trivialPivotalCategory)}`trivialPivotalCategory`
remains an explicit definition installed locally via {tactic}`letI`, matching
{name (full := TauCeti.FiniteHopfModuleCat.pivotalCategory)}`FiniteHopfModuleCat.pivotalCategory`
and {name (scope := "TauCeti.QuantumGroups.UqSl2.Pivotal")}`TauCeti.UqSl2.pivotalCategory`.

## Main declarations

* {forward}`TauCeti.FiniteHopfModuleCat.trivialPivotalCategory`: the pivotal structure given by
  $`g = 1`.
* {forward}`TauCeti.FiniteHopfModuleCat.leftDualIsoRightDual_trivialPivotalCategory`: for the
  trivial pivot, $`\operatorname{leftDualIsoRightDual}(M)` is
  {name (full := TauCeti.FiniteHopfModuleCat.leftDualIsoDual)}`leftDualIsoDual`.
* {forward}`TauCeti.FiniteHopfModuleCat.trivialSphericalCategory`: the trivial-pivot structure is
  spherical, with trace and quantum dimension computed by
  {forward (full := TauCeti.FiniteHopfModuleCat.trace_eq_smul_trivialSphericalCategory)}`trace_eq_smul_trivialSphericalCategory`
  and
  {forward (full := TauCeti.FiniteHopfModuleCat.quantumDim_eq_smul_trivialSphericalCategory)}`quantumDim_eq_smul_trivialSphericalCategory`.

## References

* P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, _Tensor Categories_, Mathematical Surveys and
  Monographs 205, Sections 2.10 and 4.7.
* C. Kassel, _Quantum Groups_, Graduate Texts in Mathematics 155, Chapters III and XIV.
-/

public noncomputable section

open CategoryTheory MonoidalCategory ExactPairing

namespace TauCeti.FiniteHopfModuleCat

open BialgebraModule

universe u v

variable {k : Type u} [Field k] {H : Type v} [Ring H] [HopfAlgebra k H] [Coalgebra.IsCocomm k H]

variable (k H) in
/-- The trivial-pivot structure ($`g = 1`) on finite-dimensional modules over a cocommutative Hopf
algebra, whose double-dual identification sends $`m` to $`\varphi \mapsto \varphi m`. Not a global
instance, because other central group-like elements of {lean}`H` give distinct pivotal structures on
the same category. -/
abbrev trivialPivotalCategory :
    letI := cocommRigidCategory k H
    PivotalCategory (FiniteHopfModuleCat k H) :=
  pivotalCategory (g := 1) (fun a => by simp) IsGroupLikeElem.one

/-- The components of {name}`trivialPivotalCategory` are {name}`unitEvalIso` for the unit
$`1 : H^x`. -/
theorem pivotalIsoApp_trivialPivotalCategory (M : FiniteHopfModuleCat k H) :
    letI := cocommRigidCategory k H
    letI := trivialPivotalCategory k H
    pivotalIsoApp M = unitEvalIso 1 (fun a => by simp) M :=
  pivotalIsoApp_pivotalCategory (fun a => by simp) IsGroupLikeElem.one M

/-- For {name}`trivialPivotalCategory`, the pivotal isomorphism $`M \cong M^{\vee\vee}` evaluates
{lean}`m` against a functional {lean}`φ` without twist: $`(j_M m)(\varphi) = \varphi m`. -/
theorem dualEquiv_pivotalIsoApp_trivialPivotalCategory_hom_apply (M : FiniteHopfModuleCat k H)
    (m : M) (φ : (Mᘁ : FiniteHopfModuleCat k H)) :
    letI := cocommRigidCategory k H
    letI := trivialPivotalCategory k H
    dualEquiv k H (Mᘁ : FiniteHopfModuleCat k H) ((pivotalIsoApp M).hom.hom.hom m) φ =
      dualEquiv k H M φ m := by
  rw [pivotalIsoApp_trivialPivotalCategory, dualEquiv_unitEvalIso_hom_apply]
  simp

/-- For {name}`trivialPivotalCategory`, the canonical pivotal identification
$`\operatorname{leftDualIsoRightDual}(M) : {}^{\vee}M \cong M^{\vee}` between the $`S^{-1}`- and
$`S`-contragredients is {name}`leftDualIsoDual`. -/
@[simp]
theorem leftDualIsoRightDual_trivialPivotalCategory (M : FiniteHopfModuleCat k H) :
    letI := cocommRigidCategory k H
    letI := trivialPivotalCategory k H
    leftDualIsoRightDual M = leftDualIsoDual HopfAlgebra.antipode_bijective_of_isCocomm M := by
  let := cocommRigidCategory k H
  let := trivialPivotalCategory k H
  ext : 1
  refine @leftDualHom_ext _ _ _ Mᘁ M (ᘁM) (pivotalExactPairing M) _ _ ?_
  rw [pivotalExactPairing_evaluation, whiskerLeft_leftDualIsoRightDual_hom_comp_evaluation]
  ext m φ
  simp only [hom_hom_comp, LinearMap.comp_apply, whiskerLeft_tmul, whiskerRight_tmul,
    evaluation_tmul, dualEquiv_pivotalIsoApp_trivialPivotalCategory_hom_apply,
    rigidCategory_evaluation]
  -- After unfolding `ᘁM` to `leftDual _ M`, `leftDualEvaluation_tmul` and
  -- `dualEquiv_leftDualIsoDual_hom_apply` identify both sides with `φ m`.
  exact (leftDualEvaluation_tmul HopfAlgebra.antipode_bijective_of_isCocomm M m φ).trans
    (congrArg (fun f : Module.Dual k M => (trivialEquiv k H).symm (f m))
      (dualEquiv_leftDualIsoDual_hom_apply HopfAlgebra.antipode_bijective_of_isCocomm M φ).symm)

/-- For {name}`trivialPivotalCategory`, the right pivotal trace of an endomorphism {lean}`f` is its
ordinary {lean}`k`-linear trace. -/
theorem rightTrace_eq_smul_trivialPivotalCategory {M : FiniteHopfModuleCat k H} (f : M ⟶ M) :
    letI := cocommRigidCategory k H
    letI := trivialPivotalCategory k H
    rightTrace f =
      LinearMap.trace k M (f.hom.hom.restrictScalars k) • 𝟙 (𝟙_ (FiniteHopfModuleCat k H)) := by
  refine (rightTrace_eq_smul (fun a => by simp) IsGroupLikeElem.one f).trans ?_
  have hid : Algebra.lsmul k k M ((1 : Hˣ) : H) ∘ₗ f.hom.hom.restrictScalars k =
      f.hom.hom.restrictScalars k := by
    ext m
    simp
  rw [hid]

/-- For {name}`trivialPivotalCategory`, the left pivotal trace of an endomorphism {lean}`f` is its
ordinary {lean}`k`-linear trace. -/
theorem leftTrace_eq_smul_trivialPivotalCategory {M : FiniteHopfModuleCat k H} (f : M ⟶ M) :
    letI := cocommRigidCategory k H
    letI := trivialPivotalCategory k H
    leftTrace f =
      LinearMap.trace k M (f.hom.hom.restrictScalars k) • 𝟙 (𝟙_ (FiniteHopfModuleCat k H)) := by
  refine (leftTrace_eq_smul (fun a => by simp) IsGroupLikeElem.one f).trans ?_
  have hid : Algebra.lsmul k k M (↑(1 : Hˣ)⁻¹ : H) ∘ₗ f.hom.hom.restrictScalars k =
      f.hom.hom.restrictScalars k := by
    ext m
    simp
  rw [hid]

variable (k H) in
/-- The trivial-pivot structure on finite-dimensional modules over a cocommutative Hopf algebra is
spherical: both pivotal traces equal the {lean}`k`-linear trace. -/
theorem trivialSphericalCategory :
    letI := cocommRigidCategory k H
    letI := trivialPivotalCategory k H
    SphericalCategory (FiniteHopfModuleCat k H) := by
  let := cocommRigidCategory k H
  let := trivialPivotalCategory k H
  exact ⟨fun f => by
    rw [leftTrace_eq_smul_trivialPivotalCategory, rightTrace_eq_smul_trivialPivotalCategory]⟩

/-- For {name}`trivialSphericalCategory`, the categorical trace of {lean}`f` is its {lean}`k`-linear
trace. -/
@[simp]
theorem trace_eq_smul_trivialSphericalCategory {M : FiniteHopfModuleCat k H} (f : M ⟶ M) :
    letI := cocommRigidCategory k H
    letI := trivialPivotalCategory k H
    haveI := trivialSphericalCategory k H
    trace f =
      LinearMap.trace k M (f.hom.hom.restrictScalars k) • 𝟙 (𝟙_ (FiniteHopfModuleCat k H)) := by
  let := cocommRigidCategory k H
  let := trivialPivotalCategory k H
  have := trivialSphericalCategory k H
  rw [trace_eq_rightTrace, rightTrace_eq_smul_trivialPivotalCategory]

/-- For {name}`trivialSphericalCategory`, the quantum dimension of {lean}`M` is
{lean}`Module.finrank k M`. -/
@[simp]
theorem quantumDim_eq_smul_trivialSphericalCategory (M : FiniteHopfModuleCat k H) :
    letI := cocommRigidCategory k H
    letI := trivialPivotalCategory k H
    haveI := trivialSphericalCategory k H
    quantumDim M = (Module.finrank k M : k) • 𝟙 (𝟙_ (FiniteHopfModuleCat k H)) := by
  let := cocommRigidCategory k H
  let := trivialPivotalCategory k H
  have := trivialSphericalCategory k H
  rw [← trace_id, trace_eq_smul_trivialSphericalCategory, hom_hom_id, LinearMap.restrictScalars_id,
    LinearMap.trace_id]

end TauCeti.FiniteHopfModuleCat
