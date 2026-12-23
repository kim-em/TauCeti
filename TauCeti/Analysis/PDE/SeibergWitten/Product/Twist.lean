/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.Product.Label
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.HermitianLine.AddCircleProd
public import TauCeti.Topology.VectorBundle.SpinStructure.Twist.FirstChernClass
public import TauCeti.Topology.VectorBundle.SpinStructure.Twist.Transitive
import scripts.DocRoles

set_option doc.verso true

/-!
# Twisted $`\mathrm{Spin}^c` structures on $`(\mathbb{R} / p\mathbb{Z}) \times Y` with pulled-back
labels

Let $`Y` be a space, $`X = (\mathbb{R} / p\mathbb{Z}) \times Y`, and $`s_0` a $`\mathrm{Spin}^c`
structure on a real vector bundle over $`X` whose first Chern class is pulled back from $`Y` along
the projection $`pr_2 : X \to Y`. For the canonical $`\mathrm{Spin}^c` structure of an almost
complex structure $`J`, $`c_1(s_0) = c_1(TX, J)`
({name (scope := "TauCeti.Topology.VectorBundle.SpinStructure.AlmostComplex.Anticanonical")}`TauCeti.OrthonormalFrameBundle.firstChernClass_canonicalSpinCStructure_eq_firstChernClass`),
and on a symplectic suspension $`X_{\varphi} = (\mathbb{R} / \mathbb{Z}) \times Y_{\varphi}` with
its block structure this class is pulled back from $`Y_{\varphi}`
({name (scope := "TauCeti.Geometry.Symplectic.Manifold.Suspension.FirstChernClass")}`TauCeti.SmoothMappingTorus.firstChernClass_suspensionAlmostComplexStructure`).
Every $`\mathrm{Spin}^c` structure inducing the same orientations is a twist $`s_0 \otimes L` of
$`s_0` by a principal $`U(1)`-bundle $`L`
({name}`TauCeti.SpinCStructure.exists_twist_equiv_iff_fiberOrientation_eq`), with Hermitian line
$`E = L \times_{U(1)} \mathbb{C}`, and

$`c_1(s_0 \otimes L) = c_1(s_0) + 2 c_1(E)`

({name}`TauCeti.SpinCStructure.firstChernClass_twist`). This file reads the integral pullback of
labels on $`X`
({name}`TauCeti.SeibergWitten.two_smul_sub_mem_range_singularCohomologyMap_snd_addCircle_iff`) on
these twists: since the cross summand $`H^1(Y; \mathbb{Z})` of $`H^2(X; \mathbb{Z})` is
torsion-free, the first Chern class of $`s_0 \otimes L` is pulled back from $`Y` if and only if
$`c_1(E)` is, every torsion class of $`H^2(Y; \mathbb{Z})` included. The classes are read in
$`H^2(X; \mathbb{Z})` through {name}`TopCat.uliftIntegralCohomologyEquiv`, since first Chern classes
take values in {lean}`ULift ℤ`.

* *Integral pullback* ({name}`TauCeti.SpinCStructure`.
  {forward (full := TauCeti.SpinCStructure.firstChernClass_twist_mem_range_singularCohomologyMap_snd_iff)}`firstChernClass_twist_mem_range_singularCohomologyMap_snd_iff`):
  $`s_0 \otimes L` has a pulled-back first Chern class if and only if $`E` has.
* *After an injective change of coefficients*, such as $`\mathbb{Z} \to \mathbb{R}`
  ({name}`TauCeti.SpinCStructure`.
  {forward (full := TauCeti.SpinCStructure.homologyMap_firstChernClass_twist_mem_range_singularCohomologyMap_snd_iff)}`homologyMap_firstChernClass_twist_mem_range_singularCohomologyMap_snd_iff`):
  $`E` has a pulled-back first Chern class if and only if the real first Chern class of
  $`s_0 \otimes L` is pulled back. So when $`c_1(E)` is not pulled back from $`Y`, neither is the
  real first Chern class of $`s_0 \otimes L`.
* *Every $`\mathrm{Spin}^c` structure* ({name}`TauCeti.SpinCStructure`.
  {forward (full := TauCeti.SpinCStructure.firstChernClass_mem_range_singularCohomologyMap_snd_iff_exists_twist)}`firstChernClass_mem_range_singularCohomologyMap_snd_iff_exists_twist`):
  a $`\mathrm{Spin}^c` structure inducing the same orientations as $`s_0` has a pulled-back first
  Chern class if and only if it is equivalent to the twist of $`s_0` by a principal $`U(1)`-bundle
  whose line has a pulled-back first Chern class. Equivalent $`\mathrm{Spin}^c` structures have the
  same first Chern class ({name}`TauCeti.OrthonormalFrameLift.Equiv.firstChernClass_eq`).
* *From a Hermitian connection* ({name}`TauCeti.SpinCStructure`.
  {forward (full := TauCeti.SpinCStructure.lineFirstChernClass_mem_range_singularCohomologyMap_snd_of_interior_eq_zero)}`lineFirstChernClass_mem_range_singularCohomologyMap_snd_of_interior_eq_zero`):
  when $`Y` is a path-connected manifold, if the determinant line of $`s_0 \otimes L` carries a
  Hermitian connection whose real curvature form $`f` has no circle component,
  $`\iota_{\partial_s} f = 0`, then $`c_1(E)` is pulled back from $`Y`, two-torsion included. The
  connection enters through the Euler class of a Hermitian line with that connection, assumed equal
  to $`c_1(s_0 \otimes L)`. For a solution of the unperturbed Seiberg–Witten equations on
  $`S^1 \times Y` with the product metric and $`\int F_A \wedge F_A \ge 0`, the energy argument
  gives $`\iota_{\partial_s} F_A = 0` (the theorem
  {name (scope := "TauCeti.Analysis.PDE.SeibergWitten.Product.DiracEnergy")}`TauCeti.SeibergWitten.interior_eq_zero_and_integralTopForm_wedge_eq_zero_of_diracOperator_eq_zero`).

## Main results

* {forward}`TauCeti.SpinCStructure.firstChernClass_twist_mem_range_singularCohomologyMap_snd_iff`:
  the integral pullback of twists.
* {name}`TauCeti.SpinCStructure`.
  {forward (full := TauCeti.SpinCStructure.homologyMap_firstChernClass_twist_mem_range_singularCohomologyMap_snd_iff)}`homologyMap_firstChernClass_twist_mem_range_singularCohomologyMap_snd_iff`:
  the same through an injective change of coefficients.
* {forward}`TauCeti.SpinCStructure.firstChernClass_mem_range_singularCohomologyMap_snd_iff_exists_twist`:
  up to equivalence, the $`\mathrm{Spin}^c` structures with pulled-back first Chern classes are the
  twists of $`s_0` by principal $`U(1)`-bundles whose lines have pulled-back first Chern classes.
* {name}`TauCeti.SpinCStructure`.
  {forward (full := TauCeti.SpinCStructure.lineFirstChernClass_mem_range_singularCohomologyMap_snd_of_interior_eq_zero)}`lineFirstChernClass_mem_range_singularCohomologyMap_snd_of_interior_eq_zero`:
  if the determinant line of a twist has a connection without circle curvature, then the first Chern
  class of the twisting line is pulled back.

## References

* S. Baldridge, _Seiberg–Witten invariants, orbifolds, and circle actions_, Trans. Amer. Math.
  Soc. 355 (2003), 1669–1697, Theorem A.
* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, §3.1.
-/

public section

noncomputable section

open Bundle CategoryTheory CovariantDerivative Limits MonoidalCategory Module
open scoped ContDiff Manifold

-- As in `TauCeti.AlgebraicTopology.Cohomology.AddCircle`: for `k = ℤ`, instance search would
-- otherwise find the `ℤ`-linear structure `Linear.preadditiveIntLinear` of a preadditive category.
attribute [local instance 1100] ModuleCat.instLinear

namespace TauCeti.SpinCStructure

variable {p : ℝ} [Fact (0 < p)] {Y : Type} [TopologicalSpace Y]
  {F : Type*} {V : AddCircle p × Y → Type}
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiberBundle F V]
  [VectorBundle ℝ F V]
  (L : AddCircle p × Y → Type) [TopologicalSpace (TotalSpace Circle L)]
  [∀ x, TopologicalSpace (L x)] [FiberBundle Circle L] [∀ x, MulAction Circleᵐᵒᵖ (L x)]
  [PrincipalBundle Circle L]
  {n : ℕ} [NeZero n]

omit [Fact (0 < p)] in
/-- Read in $`H^2((\mathbb{R} / p\mathbb{Z}) \times Y; \mathbb{Z})`, the first Chern class of a
twist is $`2 e - \kappa` for the class $`e` of the line and $`\kappa = -c_1(s)`, the form of a
label. -/
private theorem uliftIntegralCohomologyEquiv_firstChernClass_twist (s : SpinCStructure F V n) :
    (TopCat.of (AddCircle p × Y)).uliftIntegralCohomologyEquiv 2 (s.twist L).firstChernClass =
      (2 : ℤ) • (TopCat.of (AddCircle p × Y)).uliftIntegralCohomologyEquiv 2
          (lineFirstChernClass ℂ (AssociatedBundle Circle L ℂ) (finrank_self ℂ)) -
        -(TopCat.of (AddCircle p × Y)).uliftIntegralCohomologyEquiv 2 s.firstChernClass := by
  rw [firstChernClass_twist, map_add, map_nsmul]
  abel

/-- *Integral pullback of twisted $`\mathrm{Spin}^c` structures on
$`(\mathbb{R} / p\mathbb{Z}) \times Y`.* Let {lean}`s` be a $`\mathrm{Spin}^c` structure on
$`(\mathbb{R} / p\mathbb{Z}) \times Y` whose first Chern class is pulled back from {lean}`Y`, and
{lean}`L` a principal $`U(1)`-bundle with Hermitian line $`E`. Then the first Chern class of the
twist $`s \otimes L` is pulled back from {lean}`Y` if and only if $`c_1(E)` is, every torsion class
included: the cross class of $`c_1(s \otimes L) = c_1(s) + 2 c_1(E)` is twice that of $`c_1(E)`, and
$`H^1(Y; \mathbb{Z})` is torsion-free. -/
theorem firstChernClass_twist_mem_range_singularCohomologyMap_snd_iff
    (s : SpinCStructure F V n)
    (hs : (TopCat.of (AddCircle p × Y)).uliftIntegralCohomologyEquiv 2 s.firstChernClass ∈
      LinearMap.range (TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{0} ℤ))
      (k := ℤ) (M := 𝟙_ (ModuleCat.{0} ℤ))
      (CartesianMonoidalCategory.snd (TopCat.of (AddCircle p)) (TopCat.of Y)) 2).hom) :
    (TopCat.of (AddCircle p × Y)).uliftIntegralCohomologyEquiv 2 (s.twist L).firstChernClass ∈
        LinearMap.range (TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{0} ℤ))
        (k := ℤ) (M := 𝟙_ (ModuleCat.{0} ℤ))
        (CartesianMonoidalCategory.snd (TopCat.of (AddCircle p)) (TopCat.of Y)) 2).hom ↔
      (TopCat.of (AddCircle p × Y)).uliftIntegralCohomologyEquiv 2
          (lineFirstChernClass ℂ (AssociatedBundle Circle L ℂ) (finrank_self ℂ)) ∈
        LinearMap.range (TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{0} ℤ))
        (k := ℤ) (M := 𝟙_ (ModuleCat.{0} ℤ))
        (CartesianMonoidalCategory.snd (TopCat.of (AddCircle p)) (TopCat.of Y)) 2).hom := by
  rw [uliftIntegralCohomologyEquiv_firstChernClass_twist]
  exact SeibergWitten.two_smul_sub_mem_range_singularCohomologyMap_snd_addCircle_iff
    (neg_mem hs)

/-- *Pullback of twisted $`\mathrm{Spin}^c` structures through an injective change of coefficients.*
Let {lean}`s` be a $`\mathrm{Spin}^c` structure on $`(\mathbb{R} / p\mathbb{Z}) \times Y` whose
first Chern class is pulled back from {lean}`Y`, {lean}`L` a principal $`U(1)`-bundle with Hermitian
line $`E`, and $`g : \mathbb{Z} \longrightarrow M'` injective, for instance
$`\mathbb{Z} \to \mathbb{R}`. Then $`c_1(E)` is pulled back from {lean}`Y`, two-torsion included, if
and only if the image of $`c_1(s \otimes L)` in $`H^2((\mathbb{R} / p\mathbb{Z}) \times Y; M')` is.
-/
theorem homologyMap_firstChernClass_twist_mem_range_singularCohomologyMap_snd_iff
    (s : SpinCStructure F V n)
    (hs : (TopCat.of (AddCircle p × Y)).uliftIntegralCohomologyEquiv 2 s.firstChernClass ∈
      LinearMap.range (TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{0} ℤ))
      (k := ℤ) (M := 𝟙_ (ModuleCat.{0} ℤ))
      (CartesianMonoidalCategory.snd (TopCat.of (AddCircle p)) (TopCat.of Y)) 2).hom)
    {M' : ModuleCat.{0} ℤ} (g : 𝟙_ (ModuleCat.{0} ℤ) ⟶ M') (hg : Function.Injective g) :
    HomologicalComplex.homologyMap (((TopCat.toSSet.obj (TopCat.of (AddCircle p) ⊗
        TopCat.of Y)).chainComplex (𝟙_ (ModuleCat.{0} ℤ))).linearYonedaObjMap ℤ g) 2
        ((TopCat.of (AddCircle p × Y)).uliftIntegralCohomologyEquiv 2 (s.twist L).firstChernClass) ∈
      LinearMap.range (TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{0} ℤ)) (k := ℤ)
        (M := M') (CartesianMonoidalCategory.snd (TopCat.of (AddCircle p)) (TopCat.of Y)) 2).hom ↔
      (TopCat.of (AddCircle p × Y)).uliftIntegralCohomologyEquiv 2
          (lineFirstChernClass ℂ (AssociatedBundle Circle L ℂ) (finrank_self ℂ)) ∈
        LinearMap.range (TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{0} ℤ))
        (k := ℤ) (M := 𝟙_ (ModuleCat.{0} ℤ))
        (CartesianMonoidalCategory.snd (TopCat.of (AddCircle p)) (TopCat.of Y)) 2).hom := by
  rw [uliftIntegralCohomologyEquiv_firstChernClass_twist]
  exact SeibergWitten.homologyMap_two_smul_sub_mem_range_singularCohomologyMap_snd_addCircle_iff g
    hg (neg_mem hs)

/-- *The $`\mathrm{Spin}^c` structures on $`(\mathbb{R} / p\mathbb{Z}) \times Y` with pulled-back
first Chern classes.* Let {lean}`s` be a $`\mathrm{Spin}^c` structure on
$`(\mathbb{R} / p\mathbb{Z}) \times Y` whose first Chern class is pulled back from {lean}`Y`, and
{lean}`t` a $`\mathrm{Spin}^c` structure inducing the same orientation of every fibre, on a vector
bundle with continuous fibre norms. Then the first Chern class of {lean}`t` is pulled back from
{lean}`Y` if and only if {lean}`t` is equivalent to the twist of {lean}`s` by a principal
$`U(1)`-bundle whose Hermitian line has a first Chern class pulled back from {lean}`Y`. -/
theorem firstChernClass_mem_range_singularCohomologyMap_snd_iff_exists_twist
    [ContinuousFiberNorm F V] (s t : SpinCStructure F V n)
    (o : Orientation ℝ (EuclideanSpace ℝ (Fin n)) (Fin n))
    (hst : ∀ x, s.fiberOrientation o x = t.fiberOrientation o x)
    (hs : (TopCat.of (AddCircle p × Y)).uliftIntegralCohomologyEquiv 2 s.firstChernClass ∈
      LinearMap.range (TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{0} ℤ))
      (k := ℤ) (M := 𝟙_ (ModuleCat.{0} ℤ))
      (CartesianMonoidalCategory.snd (TopCat.of (AddCircle p)) (TopCat.of Y)) 2).hom) :
    (TopCat.of (AddCircle p × Y)).uliftIntegralCohomologyEquiv 2 t.firstChernClass ∈
        LinearMap.range (TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{0} ℤ))
        (k := ℤ) (M := 𝟙_ (ModuleCat.{0} ℤ))
        (CartesianMonoidalCategory.snd (TopCat.of (AddCircle p)) (TopCat.of Y)) 2).hom ↔
      ∃ (L : AddCircle p × Y → Type) (_ : TopologicalSpace (TotalSpace Circle L))
        (_ : ∀ x, TopologicalSpace (L x)) (_ : FiberBundle Circle L)
        (_ : ∀ x, MulAction Circleᵐᵒᵖ (L x)) (_ : PrincipalBundle Circle L),
        Nonempty ((s.twist L).Equiv t) ∧
          (TopCat.of (AddCircle p × Y)).uliftIntegralCohomologyEquiv 2
              (lineFirstChernClass ℂ (AssociatedBundle Circle L ℂ) (finrank_self ℂ)) ∈
            LinearMap.range (TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{0} ℤ))
            (k := ℤ) (M := 𝟙_ (ModuleCat.{0} ℤ))
            (CartesianMonoidalCategory.snd (TopCat.of (AddCircle p)) (TopCat.of Y)) 2).hom := by
  constructor
  · intro ht
    obtain ⟨L, _, _, _, _, _, ⟨φ⟩⟩ := (exists_twist_equiv_iff_fiberOrientation_eq s t o).2 hst
    refine ⟨L, _, _, _, _, _, ⟨φ⟩, ?_⟩
    rwa [← firstChernClass_twist_mem_range_singularCohomologyMap_snd_iff L s hs,
      φ.firstChernClass_eq]
  · rintro ⟨L, _, _, _, _, _, ⟨φ⟩, hL⟩
    rwa [← φ.firstChernClass_eq,
      firstChernClass_twist_mem_range_singularCohomologyMap_snd_iff L s hs]

section Connection

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [ChartedSpace H Y] [T2Space Y] [IsManifold I ∞ Y]
  {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {W : AddCircle p × Y → Type} [TopologicalSpace (TotalSpace G W)]
  [∀ x, NormedAddCommGroup (W x)] [∀ x, InnerProductSpace ℝ (W x)]
  [FiberBundle G W] [VectorBundle ℝ G W] [ContMDiffVectorBundle ∞ G W (𝓘(ℝ).prod I)]
  [IsContMDiffRiemannianBundle (𝓘(ℝ).prod I) ∞ G W]
  {cov : CovariantDerivative (𝓘(ℝ).prod I) G W} [ContMDiffCovariantDerivative cov ∞]
  {J : Π x : AddCircle p × Y, W x →L[ℝ] W x}

open IsHermitianLine in
/-- *A connection without circle curvature on the determinant line of a twist gives a pulled-back
first Chern class of the twisting line.* Let {lean}`Y` be a path-connected manifold, {lean}`s` a
$`\mathrm{Spin}^c` structure on $`(\mathbb{R} / p\mathbb{Z}) \times Y` whose first Chern class is
pulled back from {lean}`Y`, and {lean}`L` a principal $`U(1)`-bundle with Hermitian line {lean}`E`.
Let $`(W, J, \nabla)` be a Hermitian line over $`(\mathbb{R} / p\mathbb{Z}) \times Y`, oriented by
{lean}`o` as a complex line, with the first Chern class $`c_1(s \otimes L)`, whose real curvature
form $`f` (with $`i F_{\nabla} = -f`) satisfies $`\iota_{\partial_s} f = 0` for the unit field
$`\partial_s = (1, 0)` of the circle factor. Then $`c_1(E)` is pulled back from {lean}`Y`,
two-torsion included. -/
theorem lineFirstChernClass_mem_range_singularCohomologyMap_snd_of_interior_eq_zero
    [PathConnectedSpace Y] (s : SpinCStructure F V n)
    (hs : (TopCat.of (AddCircle p × Y)).uliftIntegralCohomologyEquiv 2 s.firstChernClass ∈
      LinearMap.range (TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{0} ℤ))
      (k := ℤ) (M := 𝟙_ (ModuleCat.{0} ℤ))
      (CartesianMonoidalCategory.snd (TopCat.of (AddCircle p)) (TopCat.of Y)) 2).hom)
    (hL : cov.IsHermitianLine J) (o : VectorBundleOrientation G W (Fin 2))
    (hJo : ∀ x, ∃ b : OrthonormalBasis (Fin 2) ℝ (W x),
      b.toBasis.orientation = o x ∧ J x (b 0) = b 1)
    (hι : RoughForm.interior (I := 𝓘(ℝ).prod I) (M := AddCircle p × Y) (F := ℝ)
      (fun _ ↦ ((1 : ℝ), (0 : E))) (cov.lineCurvatureForm J) = 0)
    (hW : o.eulerClass hL.finrank_eq_two = (s.twist L).firstChernClass) :
    (TopCat.of (AddCircle p × Y)).uliftIntegralCohomologyEquiv 2
        (lineFirstChernClass ℂ (AssociatedBundle Circle L ℂ) (finrank_self ℂ)) ∈
      LinearMap.range (TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{0} ℤ))
      (k := ℤ) (M := 𝟙_ (ModuleCat.{0} ℤ))
      (CartesianMonoidalCategory.snd (TopCat.of (AddCircle p)) (TopCat.of Y)) 2).hom := by
  refine (firstChernClass_twist_mem_range_singularCohomologyMap_snd_iff L s hs).1 ?_
  rw [← hW]
  exact
    uliftIntegralCohomologyEquiv_eulerClass_mem_range_singularCohomologyMap_snd_of_interior_eq_zero
      hL o hJo hι

end Connection

end TauCeti.SpinCStructure
