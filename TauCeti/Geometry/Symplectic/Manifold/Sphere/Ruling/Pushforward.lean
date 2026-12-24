/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Diffeomorphism.Sphere.HomologyAction
public import TauCeti.Geometry.Manifold.Degree.DeRham
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Pullback
public import TauCeti.Geometry.Symplectic.Manifold.Sphere.ProductRotation
public import TauCeti.Geometry.Symplectic.Manifold.Sphere.Ruling.Incidence
import Mathlib.RingTheory.Flat.TorsionFree
import scripts.DocRoles

set_option doc.verso true

/-!
# Gromov's group $`G_0` acts on incident ruling spheres

Let $`S^2 = \operatorname{OnePoint}(\mathbb{C})` be the Riemann sphere and $`p_0` a point of it. The
incidence space {forward_lean}`TauCeti.rulingIncidence J p₀` of an almost complex structure $`J` on
$`S^2 \times S^2` consists of the pairs $`(u, v)` of smooth $`J`-holomorphic spheres of bidegrees
$`(1, 0)` and $`(0, 1)`, the classes $`A = [S^2 \times pt]` and $`B = [pt \times S^2]`, with
$`u p_0 = v p_0`. For a two-form $`\Omega` on $`S^2 \times S^2`, the *incidence bundle*
{forward_lean}`TauCeti.rulingIncidenceBundle Ω p₀` consists of the triples $`(J, u, v)` with $`J`
tamed by $`\Omega` and $`(u, v)` in the incidence space of $`J`. This is the space $`E` through
which Gromov compares the group $`G_0` of symplectomorphisms of the equal-area $`S^2 \times S^2`
acting trivially on $`H_2(S^2 \times S^2; \mathbb{Z})` with the rotation group
$`\operatorname{SO}(3) \times \operatorname{SO}(3)`.

*Bidegrees.* The bidegree of a sphere $`u` is the pair of mapping degrees of its components
$`pr_1 \circ u` and $`pr_2 \circ u`. If a smooth self-map $`g` of $`S^2 \times S^2` acts trivially
on $`H_2(S^2 \times S^2; \mathbb{R})`, then $`pr_1 \circ g` and $`pr_1` induce the same map
$`H_2(S^2 \times S^2; \mathbb{R}) \to H_2(S^2; \mathbb{R})`, and likewise for $`pr_2`, so
$`g \circ u` has the same bidegree as $`u`: the degree of $`p \circ g \circ u` only depends on the
homology map of $`g`
({name}`TauCeti.degree_comp_comp_eq_degree_comp_comp_of_singularHomologyMap_eq`). If instead $`g`
acts on $`H_2(S^2 \times S^2; \mathbb{R})` as the factor swap does, then composing with $`g`
exchanges the two degrees. A diffeomorphism $`\varphi` acting on $`H_2(S^2 \times S^2; \mathbb{Z})`
as the identity or as the swap acts on $`H_2(S^2 \times S^2; \mathbb{R})` in the same way
({name}`Diffeomorph.singularHomologyMap_onePoint_prod_eq_of_singularHomologyAction_eq`), and by
{name (scope := "TauCeti.Geometry.Symplectic.Manifold.Sphere.HomologyAction")}`TauCeti.SmoothTwoForm.singularHomologyAction_eq_one_or_eq_prodComm_onePoint`
every symplectomorphism of the equal-area form is of one of these two kinds.

*The action on incidence data.* A diffeomorphism $`\varphi` of $`S^2 \times S^2` pushes a triple
$`(J, u, v)` forward to
$`\varphi \cdot (J, u, v) = (\varphi_* J, \varphi \circ u, \varphi \circ v)`, where
$`\varphi_* J = (\varphi^{-1})^* J` ({forward}`TauCeti.rulingPushforward`). This is an action of the
diffeomorphism group ({forward}`TauCeti.rulingPushforward_one`,
{forward}`TauCeti.rulingPushforward_mul`), and $`\varphi` is pseudoholomorphic from $`J` to
$`\varphi_* J`, so composing with $`\varphi` turns $`J`-holomorphic spheres into
$`\varphi_* J`-holomorphic ones and back
({name}`TauCeti.SmoothAlmostComplexStructure.isPseudoholomorphic_comp_iff`). When $`\varphi` acts
trivially on $`H_2(S^2 \times S^2; \mathbb{Z})` it preserves bidegrees, so it maps the incidence
space of $`J` onto that of $`\varphi_* J`
({forward}`TauCeti.rulingPushforward_mem_rulingIncidence_iff`), and the two incidence spaces are
homeomorphic for the compact-open topology
({forward}`TauCeti.rulingIncidenceHomeomorphPullbackSymm`); a diffeomorphism acting on homology as
the swap maps it onto the incidence space of $`\varphi_* J` with the two spheres exchanged
({forward}`TauCeti.comp_swap_mem_rulingIncidence_pullback_symm_iff`). When moreover $`\varphi`
preserves $`\Omega`, it maps tame structures to tame structures
({name}`TauCeti.SmoothTwoForm.tames_pullback_symm_iff`), so $`G_0` acts on the incidence bundle
({forward}`TauCeti.rulingPushforward_mem_rulingIncidenceBundle_iff`).

*The pushforward of the standard data.* For the product structure $`J_0 = i \times i`, the standard
leaves $`z \mapsto (z, p_0)` and $`w \mapsto (p_0, w)` form an incident pair. Pushing this triple
forward along $`\varphi \in G_0` gives Gromov's map $`A : G_0 \to E`,
$`A(\varphi) = (\varphi_* J_0, \varphi \circ u_0, \varphi \circ v_0)`
({forward}`TauCeti.rulingStandardPushforward`), defined whenever $`\Omega` tames $`J_0`. It sends
the identity to the standard triple ({forward}`TauCeti.coe_rulingStandardPushforward_one`), it is
equivariant, being the orbit map of the standard triple
({forward}`TauCeti.coe_rulingStandardPushforward_mul`), and on the product rotations
$`(x, y) \mapsto (g \cdot x, h \cdot y)` of the split form
$`pr_1^*(a \cdot \omega_{FS}) + pr_2^*(b \cdot \omega_{FS})`, which preserve $`J_0`
({name}`TauCeti.pullback_moebiusProdHom_ofComplexManifold_prod`), it is the parametrization
{forward_lean}`TauCeti.rulingLeafPair p₀ (g, h)` of the fibre over $`J_0`
({forward}`TauCeti.coe_rulingStandardPushforward_moebiusProdHom`).

## Main definitions

* {forward_lean}`TauCeti.rulingIncidenceBundle Ω p₀`: the triples $`(J, u, v)` with $`J` tamed by
  $`\Omega` and $`(u, v)` incident ruling spheres for $`J`.
* {forward_lean}`TauCeti.rulingPushforward φ`: the pushforward
  $`(J, u, v) \mapsto (\varphi_* J, \varphi \circ u, \varphi \circ v)`.
* {forward}`TauCeti.rulingStandardPushforward`: Gromov's map $`A : G_0 \to E`, the pushforward of
  the standard triple.

## Main results

* {forward}`TauCeti.rulingPushforward_mem_rulingIncidence_iff`,
  {forward}`TauCeti.comp_swap_mem_rulingIncidence_pullback_symm_iff`: diffeomorphisms acting on
  $`H_2(S^2 \times S^2; \mathbb{Z})` as the identity preserve the incidence spaces, and those acting
  as the swap exchange the two spheres.
* {forward}`TauCeti.rulingIncidenceHomeomorphPullbackSymm`: the homeomorphism of incidence spaces
  induced by a diffeomorphism acting trivially on $`H_2(S^2 \times S^2; \mathbb{Z})`.
* {forward}`TauCeti.rulingPushforward_mem_rulingIncidenceBundle_iff`: $`G_0` acts on the incidence
  bundle.
* {forward}`TauCeti.coe_rulingStandardPushforward_mul`,
  {forward}`TauCeti.coe_rulingStandardPushforward_moebiusProdHom`: $`A` is the orbit map of the
  standard triple, and it parametrizes the fibre over $`J_0` on the product rotations.

## References

* M. Gromov, _Pseudo holomorphic curves in symplectic manifolds_, Inventiones Mathematicae 82
  (1985), 307–347, §2.4 (the symplectomorphism group of $`S^2 \times S^2`).
* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, 2nd ed., AMS
  Colloquium Publications 52, 2012, Section 9.5 (the symplectomorphism group of $`S^2 \times S^2`).
-/

public section

noncomputable section

open CategoryTheory AlgebraicTopology Function
open scoped Manifold ContDiff MatrixGroups TauCeti.ComplexManifold

namespace TauCeti

attribute [local instance] Complex.finrank_real_complex_fact

/-! ### The pushforward of incidence data -/

section Pushforward

/-- *The pushforward of incidence data along a diffeomorphism.* A diffeomorphism {lean}`φ` of
$`S^2 \times S^2` sends a triple $`(J, u, v)` of an almost complex structure and two spheres to
$`(\varphi_* J, \varphi \circ u, \varphi \circ v)`, where $`\varphi_* J = (\varphi^{-1})^* J` is the
structure for which {lean}`φ` is pseudoholomorphic from $`J`. -/
def rulingPushforward
    (φ : (OnePoint ℂ × OnePoint ℂ) ≃ₘ⟮𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)⟯
      (OnePoint ℂ × OnePoint ℂ))
    (x : SmoothAlmostComplexStructure (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (OnePoint ℂ × OnePoint ℂ) ×
      (C(OnePoint ℂ, OnePoint ℂ × OnePoint ℂ) × C(OnePoint ℂ, OnePoint ℂ × OnePoint ℂ))) :
    SmoothAlmostComplexStructure (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (OnePoint ℂ × OnePoint ℂ) ×
      (C(OnePoint ℂ, OnePoint ℂ × OnePoint ℂ) × C(OnePoint ℂ, OnePoint ℂ × OnePoint ℂ)) :=
  (x.1.pullback φ.symm, ((⟨φ, φ.continuous⟩ : C(_, _)).comp x.2.1,
    (⟨φ, φ.continuous⟩ : C(_, _)).comp x.2.2))

variable {φ ψ : (OnePoint ℂ × OnePoint ℂ) ≃ₘ⟮𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)⟯
    (OnePoint ℂ × OnePoint ℂ)}
  {x : SmoothAlmostComplexStructure (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (OnePoint ℂ × OnePoint ℂ) ×
    (C(OnePoint ℂ, OnePoint ℂ × OnePoint ℂ) × C(OnePoint ℂ, OnePoint ℂ × OnePoint ℂ))}

@[simp]
theorem rulingPushforward_fst : (rulingPushforward φ x).1 = x.1.pullback φ.symm :=
  (rfl)

@[simp]
theorem rulingPushforward_snd_fst_apply (z : OnePoint ℂ) :
    (rulingPushforward φ x).2.1 z = φ (x.2.1 z) :=
  (rfl)

@[simp]
theorem rulingPushforward_snd_snd_apply (z : OnePoint ℂ) :
    (rulingPushforward φ x).2.2 z = φ (x.2.2 z) :=
  (rfl)

/-- The identity diffeomorphism pushes every triple forward to itself. -/
@[simp]
theorem rulingPushforward_one : rulingPushforward 1 x = x := by
  -- The inverse of the identity is the identity, along which pulling back does nothing.
  exact Prod.ext (by
      rw [rulingPushforward_fst, ← Diffeomorph.inv_def, inv_one,
        SmoothAlmostComplexStructure.pullback_one])
    (Prod.ext (ContinuousMap.ext fun _ ↦ rfl) (ContinuousMap.ext fun _ ↦ rfl))

/-- *The pushforward is an action of the diffeomorphism group*:
$`(\varphi \psi) \cdot (J, u, v) = \varphi \cdot (\psi \cdot (J, u, v))`. -/
theorem rulingPushforward_mul :
    rulingPushforward (φ * ψ) x = rulingPushforward φ (rulingPushforward ψ x) := by
  -- `(φ ψ)⁻¹ = ψ⁻¹ φ⁻¹`, and pulling back is a right action.
  exact Prod.ext (by
      rw [rulingPushforward_fst, rulingPushforward_fst, rulingPushforward_fst,
        ← Diffeomorph.inv_def (φ * ψ), mul_inv_rev, Diffeomorph.inv_def ψ, Diffeomorph.inv_def φ,
        SmoothAlmostComplexStructure.pullback_mul])
    (Prod.ext (ContinuousMap.ext fun _ ↦ rfl) (ContinuousMap.ext fun _ ↦ rfl))

/-- Composing a sphere {lean}`w` with a diffeomorphism {lean}`φ` preserves smoothness and turns
{lean}`J`-holomorphic spheres into $`\varphi_* J`-holomorphic spheres, and back; {lean}`P` and
{lean}`P'` are conditions which agree for smooth {lean}`w`. -/
private theorem comp_sphere_iff
    {J : SmoothAlmostComplexStructure (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (OnePoint ℂ × OnePoint ℂ)}
    {w : OnePoint ℂ → OnePoint ℂ × OnePoint ℂ} {P P' : Prop}
    (hP : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞ w → (P ↔ P')) :
    (ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞ (φ ∘ w) ∧
        IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))
          (J.pullback φ.symm) (φ ∘ w) ∧ P) ↔
      (ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞ w ∧
        IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)) J w ∧
          P') := by
  rw [φ.contMDiff_diffeomorph_comp_iff le_rfl,
    SmoothAlmostComplexStructure.isPseudoholomorphic_comp_iff,
    SmoothAlmostComplexStructure.pullback_pullback_symm]
  exact and_congr_right fun hw ↦ and_congr_right fun _ ↦ hP hw

/-- *Diffeomorphisms acting trivially on integral homology act on incident pairs.* If a
diffeomorphism {lean}`φ` of $`S^2 \times S^2` acts trivially on $`H_2(S^2 \times S^2; \mathbb{Z})`,
it pushes the incidence space of $`J` onto that of $`\varphi_* J`:
$`(\varphi \circ u, \varphi \circ v)` is an incident pair of ruling spheres for $`\varphi_* J`
exactly when $`(u, v)` is one for $`J`. -/
theorem rulingPushforward_mem_rulingIncidence_iff
    (hφ : Homeomorph.singularHomologyAction (ModuleCat.of ℤ (ULift.{0} ℤ)) 2
      (Diffeomorph.toHomeomorphHom φ) = 1) {p₀ : OnePoint ℂ} :
    (rulingPushforward φ x).2 ∈ rulingIncidence (rulingPushforward φ x).1 p₀ ↔
      x.2 ∈ rulingIncidence x.1 p₀ := by
  -- `φ` induces the same map of `H₂(S² × S²; ℝ)` as the identity.
  have hH := Diffeomorph.singularHomologyMap_onePoint_prod_eq_of_singularHomologyAction_eq ℝ 2
    (φ := φ) (ψ := 1) (by rw [hφ, map_one, map_one])
  obtain ⟨J, u, v⟩ := x
  simp only [rulingPushforward, mem_rulingIncidence_iff, ContinuousMap.coe_comp,
    ContinuousMap.coe_mk, ContinuousMap.comp_apply]
  refine and_congr (comp_sphere_iff fun hu ↦ ?_) (and_congr (comp_sphere_iff fun hv ↦ ?_)
    φ.injective.eq_iff) <;>
  rw [degree_comp_comp_eq_degree_comp_comp_of_singularHomologyMap_eq _ _ contMDiff_fst
      φ.contMDiff (Diffeomorph.contMDiff 1) hH ‹_›,
    degree_comp_comp_eq_degree_comp_comp_of_singularHomologyMap_eq _ _ contMDiff_snd
      φ.contMDiff (Diffeomorph.contMDiff 1) hH ‹_›, Diffeomorph.coe_one, Function.id_comp]

/-- *Diffeomorphisms acting as the swap exchange the incident pairs.* If a diffeomorphism {lean}`φ`
of $`S^2 \times S^2` acts on $`H_2(S^2 \times S^2; \mathbb{Z})` as the factor swap does, then
$`(\varphi \circ v, \varphi \circ u)` is an incident pair of ruling spheres for $`\varphi_* J`
exactly when $`(u, v)` is one for {lean}`J`: composing with {lean}`φ` exchanges the two ruling
classes. -/
theorem comp_swap_mem_rulingIncidence_pullback_symm_iff
    (hφ : Homeomorph.singularHomologyAction (ModuleCat.of ℤ (ULift.{0} ℤ)) 2
      (Diffeomorph.toHomeomorphHom φ) =
        Homeomorph.singularHomologyAction (ModuleCat.of ℤ (ULift.{0} ℤ)) 2
          (Diffeomorph.toHomeomorphHom
            (Diffeomorph.prodComm 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (OnePoint ℂ) (OnePoint ℂ) ∞)))
    {J : SmoothAlmostComplexStructure (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (OnePoint ℂ × OnePoint ℂ)}
    {p₀ : OnePoint ℂ} {e : C(OnePoint ℂ, OnePoint ℂ × OnePoint ℂ) ×
      C(OnePoint ℂ, OnePoint ℂ × OnePoint ℂ)} :
    ((⟨φ, φ.continuous⟩ : C(_, _)).comp e.2, (⟨φ, φ.continuous⟩ : C(_, _)).comp e.1) ∈
        rulingIncidence (J.pullback φ.symm) p₀ ↔
      e ∈ rulingIncidence J p₀ := by
  -- `φ` induces the same map of `H₂(S² × S²; ℝ)` as the factor swap, whose components are the
  -- projections in the other order.
  have hH := Diffeomorph.singularHomologyMap_onePoint_prod_eq_of_singularHomologyAction_eq ℝ 2 hφ
  have hfst (w : OnePoint ℂ → OnePoint ℂ × OnePoint ℂ) :
      Prod.fst ∘ Diffeomorph.prodComm 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (OnePoint ℂ) (OnePoint ℂ) ∞ ∘ w =
        Prod.snd ∘ w := by
    rw [Diffeomorph.coe_prodComm]
    exact funext fun _ ↦ Prod.fst_swap
  have hsnd (w : OnePoint ℂ → OnePoint ℂ × OnePoint ℂ) :
      Prod.snd ∘ Diffeomorph.prodComm 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (OnePoint ℂ) (OnePoint ℂ) ∞ ∘ w =
        Prod.fst ∘ w := by
    rw [Diffeomorph.coe_prodComm]
    exact funext fun _ ↦ Prod.snd_swap
  obtain ⟨u, v⟩ := e
  simp only [mem_rulingIncidence_iff, ContinuousMap.coe_comp, ContinuousMap.coe_mk,
    ContinuousMap.comp_apply]
  refine (and_congr (comp_sphere_iff fun hv ↦ ?_) (and_congr (comp_sphere_iff fun hu ↦ ?_)
    (φ.injective.eq_iff.trans eq_comm))).trans and_left_comm <;>
  rw [degree_comp_comp_eq_degree_comp_comp_of_singularHomologyMap_eq _ _ contMDiff_fst
      φ.contMDiff (Diffeomorph.contMDiff _) hH ‹_›,
    degree_comp_comp_eq_degree_comp_comp_of_singularHomologyMap_eq _ _ contMDiff_snd
      φ.contMDiff (Diffeomorph.contMDiff _) hH ‹_›, hfst, hsnd, and_comm]

/-- *The homeomorphism of incidence spaces induced by a homologically trivial diffeomorphism.*
Postcomposition with a diffeomorphism {lean}`φ` of $`S^2 \times S^2` acting trivially on
$`H_2(S^2 \times S^2; \mathbb{Z})` identifies the incident pairs of {lean}`J`-holomorphic ruling
spheres with those of $`\varphi_* J`-holomorphic ruling spheres, for the compact-open topology. -/
def rulingIncidenceHomeomorphPullbackSymm
    (hφ : Homeomorph.singularHomologyAction (ModuleCat.of ℤ (ULift.{0} ℤ)) 2
      (Diffeomorph.toHomeomorphHom φ) = 1)
    (J : SmoothAlmostComplexStructure (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (OnePoint ℂ × OnePoint ℂ))
    (p₀ : OnePoint ℂ) :
    rulingIncidence J p₀ ≃ₜ rulingIncidence (J.pullback φ.symm) p₀ :=
  (((Homeomorph.refl _).arrowCongr φ.toHomeomorph).prodCongr
    ((Homeomorph.refl _).arrowCongr φ.toHomeomorph)).subtype fun e ↦
      (rulingPushforward_mem_rulingIncidence_iff (x := (J, e)) hφ).symm

/-- {name}`TauCeti.rulingIncidenceHomeomorphPullbackSymm` composes both spheres of the pair with
{lean}`φ`. -/
@[simp]
theorem coe_rulingIncidenceHomeomorphPullbackSymm_apply
    (hφ : Homeomorph.singularHomologyAction (ModuleCat.of ℤ (ULift.{0} ℤ)) 2
      (Diffeomorph.toHomeomorphHom φ) = 1)
    {J : SmoothAlmostComplexStructure (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (OnePoint ℂ × OnePoint ℂ)}
    {p₀ : OnePoint ℂ} (e : rulingIncidence J p₀) :
    (rulingIncidenceHomeomorphPullbackSymm hφ J p₀ e :
        C(OnePoint ℂ, OnePoint ℂ × OnePoint ℂ) × C(OnePoint ℂ, OnePoint ℂ × OnePoint ℂ)) =
      ((⟨φ, φ.continuous⟩ : C(_, _)).comp e.val.1, (⟨φ, φ.continuous⟩ : C(_, _)).comp e.val.2) :=
  Prod.ext (ContinuousMap.ext fun _ ↦ rfl) (ContinuousMap.ext fun _ ↦ rfl)

/-- The inverse of {name}`TauCeti.rulingIncidenceHomeomorphPullbackSymm` composes both spheres of
the pair with $`\varphi^{-1}`. -/
@[simp]
theorem coe_rulingIncidenceHomeomorphPullbackSymm_symm_apply
    (hφ : Homeomorph.singularHomologyAction (ModuleCat.of ℤ (ULift.{0} ℤ)) 2
      (Diffeomorph.toHomeomorphHom φ) = 1)
    {J : SmoothAlmostComplexStructure (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (OnePoint ℂ × OnePoint ℂ)}
    {p₀ : OnePoint ℂ} (e : rulingIncidence (J.pullback φ.symm) p₀) :
    ((rulingIncidenceHomeomorphPullbackSymm hφ J p₀).symm e :
        C(OnePoint ℂ, OnePoint ℂ × OnePoint ℂ) × C(OnePoint ℂ, OnePoint ℂ × OnePoint ℂ)) =
      ((⟨φ.symm, φ.symm.continuous⟩ : C(_, _)).comp e.val.1,
        (⟨φ.symm, φ.symm.continuous⟩ : C(_, _)).comp e.val.2) :=
  Prod.ext (ContinuousMap.ext fun _ ↦ rfl) (ContinuousMap.ext fun _ ↦ rfl)

end Pushforward

/-! ### The incidence bundle and the pushforward of the standard data -/

section Bundle

/-- *The incidence bundle of the rulings of $`S^2 \times S^2`.* For a two-form {lean}`Ω` on
$`S^2 \times S^2` and a base point {lean}`p₀` of the Riemann sphere, the triples $`(J, u, v)` of an
almost complex structure $`J` tamed by {lean}`Ω` and a pair $`(u, v)` in the incidence space
{forward_lean}`TauCeti.rulingIncidence J p₀`: smooth $`J`-holomorphic spheres of the ruling classes
$`A` and $`B` agreeing at {lean}`p₀`. -/
def rulingIncidenceBundle
    (Ω : SmoothTwoForm (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (OnePoint ℂ × OnePoint ℂ)) (p₀ : OnePoint ℂ) :
    Set (SmoothAlmostComplexStructure (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (OnePoint ℂ × OnePoint ℂ) ×
      (C(OnePoint ℂ, OnePoint ℂ × OnePoint ℂ) × C(OnePoint ℂ, OnePoint ℂ × OnePoint ℂ))) :=
  {x | Ω.Tames x.1 ∧ x.2 ∈ rulingIncidence x.1 p₀}

variable {Ω : SmoothTwoForm (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (OnePoint ℂ × OnePoint ℂ)} {p₀ : OnePoint ℂ}
  {φ : (OnePoint ℂ × OnePoint ℂ) ≃ₘ⟮𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)⟯
    (OnePoint ℂ × OnePoint ℂ)}
  {x : SmoothAlmostComplexStructure (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (OnePoint ℂ × OnePoint ℂ) ×
    (C(OnePoint ℂ, OnePoint ℂ × OnePoint ℂ) × C(OnePoint ℂ, OnePoint ℂ × OnePoint ℂ))}

theorem mem_rulingIncidenceBundle_iff :
    x ∈ rulingIncidenceBundle Ω p₀ ↔ Ω.Tames x.1 ∧ x.2 ∈ rulingIncidence x.1 p₀ :=
  Iff.rfl

/-- *$`G_0` acts on the incidence bundle.* A diffeomorphism {lean}`φ` of $`S^2 \times S^2`
preserving {lean}`Ω` and acting trivially on $`H_2(S^2 \times S^2; \mathbb{Z})`, that is, an element
of Gromov's group $`G_0` when {lean}`Ω` is the equal-area form, pushes a triple $`(J, u, v)` forward
into the incidence bundle exactly when the triple lies in it. -/
theorem rulingPushforward_mem_rulingIncidenceBundle_iff
    (hφ : φ ∈ Ω.homologicallyTrivialStabilizer (ModuleCat.of ℤ (ULift.{0} ℤ)) 2) :
    rulingPushforward φ x ∈ rulingIncidenceBundle Ω p₀ ↔ x ∈ rulingIncidenceBundle Ω p₀ := by
  rw [SmoothForm.mem_homologicallyTrivialStabilizer] at hφ
  exact and_congr (SmoothTwoForm.tames_pullback_symm_iff hφ.1)
    (rulingPushforward_mem_rulingIncidence_iff hφ.2)

/-- *Gromov's map $`A : G_0 \to E`, the pushforward of the standard data.* If {lean}`Ω` tames the
product structure $`J_0 = i \times i`, an element {lean}`φ` of the group of diffeomorphisms
preserving {lean}`Ω` and acting trivially on $`H_2(S^2 \times S^2; \mathbb{Z})` is sent to the
triple $`(\varphi_* J_0, \varphi \circ u_0, \varphi \circ v_0)` of the incidence bundle, where
$`u_0 = (z \mapsto (z, p_0))` and $`v_0 = (w \mapsto (p_0, w))` are the standard leaves through
$`(p_0, p_0)`. -/
def rulingStandardPushforward
    (hω : Ω.Tames ((SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)).prod
      (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))))
    (p₀ : OnePoint ℂ) (φ : Ω.homologicallyTrivialStabilizer (ModuleCat.of ℤ (ULift.{0} ℤ)) 2) :
    rulingIncidenceBundle Ω p₀ :=
  ⟨rulingPushforward φ ((SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)).prod
      (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)), rulingLeafPair p₀ 1),
    (rulingPushforward_mem_rulingIncidenceBundle_iff φ.property).2
      ⟨hω, rulingLeafPair_mem_rulingIncidence p₀ 1⟩⟩

variable {hω : Ω.Tames ((SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)).prod
  (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)))}

theorem coe_rulingStandardPushforward
    (φ : Ω.homologicallyTrivialStabilizer (ModuleCat.of ℤ (ULift.{0} ℤ)) 2) :
    (rulingStandardPushforward hω p₀ φ : SmoothAlmostComplexStructure (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ))
        (OnePoint ℂ × OnePoint ℂ) ×
          (C(OnePoint ℂ, OnePoint ℂ × OnePoint ℂ) × C(OnePoint ℂ, OnePoint ℂ × OnePoint ℂ))) =
      rulingPushforward φ ((SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)).prod
        (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)), rulingLeafPair p₀ 1) :=
  (rfl)

/-- *$`A` sends the identity to the standard data*: the product structure with the standard
leaves through $`(p_0, p_0)`. -/
@[simp]
theorem coe_rulingStandardPushforward_one :
    (rulingStandardPushforward hω p₀ 1 : SmoothAlmostComplexStructure (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ))
        (OnePoint ℂ × OnePoint ℂ) ×
          (C(OnePoint ℂ, OnePoint ℂ × OnePoint ℂ) × C(OnePoint ℂ, OnePoint ℂ × OnePoint ℂ))) =
      ((SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)).prod
        (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)), rulingLeafPair p₀ 1) :=
  rulingPushforward_one

/-- *$`A` is equivariant*: it is the orbit map of the standard data,
$`A(\varphi \psi) = \varphi \cdot A(\psi)`. -/
theorem coe_rulingStandardPushforward_mul
    (φ ψ : Ω.homologicallyTrivialStabilizer (ModuleCat.of ℤ (ULift.{0} ℤ)) 2) :
    (rulingStandardPushforward hω p₀ (φ * ψ) : SmoothAlmostComplexStructure (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ))
        (OnePoint ℂ × OnePoint ℂ) ×
          (C(OnePoint ℂ, OnePoint ℂ × OnePoint ℂ) × C(OnePoint ℂ, OnePoint ℂ × OnePoint ℂ))) =
      rulingPushforward φ (rulingStandardPushforward hω p₀ ψ) :=
  rulingPushforward_mul

/-- *On the product rotations, $`A` parametrizes the fibre over the product structure.* For the
split form $`pr_1^*(a \cdot \omega_{FS}) + pr_2^*(b \cdot \omega_{FS})` and rotations {lean}`g`,
$`h` in $`\operatorname{PSU}(2)`, the image under $`A` of the product rotation
$`(x, y) \mapsto (g \cdot x, h \cdot y)` is the product structure with the pair of leaves
$`(z \mapsto (g \cdot z, h \cdot p_0), w \mapsto (g \cdot p_0, h \cdot w))`
({name}`TauCeti.rulingLeafPair`). -/
theorem coe_rulingStandardPushforward_moebiusProdHom {a b : ℝ}
    {hω : ((a • OnePoint.fubiniStudyForm).prod (b • OnePoint.fubiniStudyForm)).Tames
      ((SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)).prod
        (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)))}
    {g : PSL(2, ℂ) × PSL(2, ℂ)} (hg₁ : g.1 ∈ Matrix.specialUnitaryGroup.toPSL.range)
    (hg₂ : g.2 ∈ Matrix.specialUnitaryGroup.toPSL.range) :
    (rulingStandardPushforward hω p₀
        ⟨moebiusProdHom g, moebiusProdHom_mem_homologicallyTrivialStabilizer a b hg₁ hg₂⟩ :
          SmoothAlmostComplexStructure (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (OnePoint ℂ × OnePoint ℂ) ×
            (C(OnePoint ℂ, OnePoint ℂ × OnePoint ℂ) × C(OnePoint ℂ, OnePoint ℂ × OnePoint ℂ))) =
      ((SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)).prod
        (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)), rulingLeafPair p₀ g) := by
  -- The inverse of the rotation of `g` is the rotation of `g⁻¹`.
  have hsymm : (moebiusProdHom g).symm = moebiusProdHom g⁻¹ := by
    rw [← Diffeomorph.inv_def, map_inv]
  refine Prod.ext ?_ (Prod.ext (ContinuousMap.ext fun z ↦ ?_) (ContinuousMap.ext fun w ↦ ?_))
  · rw [coe_rulingStandardPushforward, rulingPushforward_fst, hsymm,
      pullback_moebiusProdHom_ofComplexManifold_prod]
  · simp [coe_rulingStandardPushforward, rulingLeafPair_fst_apply]
  · simp [coe_rulingStandardPushforward, rulingLeafPair_snd_apply]

end Bundle

end TauCeti
