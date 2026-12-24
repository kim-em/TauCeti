/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.HomeomorphAction
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.FundamentalClass
public import TauCeti.Geometry.Diffeomorphism.Evaluation
public import TauCeti.Geometry.Manifold.Diffeomorph.Prod
public import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth
public import Mathlib.Topology.LocallyConstant.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The action of diffeomorphisms on singular homology

A $`C^n` diffeomorphism of a manifold $`M` acts on each singular homology group $`H_m(M; R)` through
its underlying homeomorphism ({name}`Homeomorph.singularHomologyAction` composed with
{name}`Diffeomorph.toHomeomorphHom`). On a compact manifold with locally compact model, evaluation
is continuous for the weak Whitney topology on $`\operatorname{Diff}(M)`, so a path from the
identity to $`\varphi` in $`\operatorname{Diff}(M)` is a homotopy from the identity of $`M` to
$`\varphi`. Hence every diffeomorphism in the identity path component of $`\operatorname{Diff}(M)`
acts trivially on homology
({forward}`Diffeomorph.singularHomologyAction_toHomeomorphHom_eq_one_of_joined`): the action factors
through the group of isotopy classes. Consequently a diffeomorphism acting nontrivially on homology
is not isotopic to the identity. For the factor swap $`(x, y) \mapsto (y, x)` of $`M \times M` this
holds as soon as $`M` is nonempty and has nontrivial homology in some positive degree
({forward}`Diffeomorph.not_joined_one_prodComm`).

For a smooth form $`\sigma` on $`M`, such as a symplectic form, the diffeomorphisms preserving
$`\sigma` form the stabilizer {name}`TauCeti.SmoothForm.diffeomorphStabilizer` of σ, the
symplectomorphism group when $`\sigma` is symplectic. Its *homologically trivial* part
{forward}`TauCeti.SmoothForm.homologicallyTrivialStabilizer` of σ, R and m is the kernel of its
action on $`H_m(M; R)`. For the product of two area forms of equal area on $`S^2 \times S^2`, with
$`m = 2` and integral coefficients, this is the group $`G_0` in Gromov's description of the
symplectomorphism group of $`S^2 \times S^2`: the full group acts on
$`H_2(S^2 \times S^2; \mathbb{Z}) = \mathbb{Z} A \oplus \mathbb{Z} B` by permuting the classes $`A`
and $`B` of the two rulings. The kernel is a normal subgroup of the stabilizer and contains the
identity path component of the stabilizer
({forward}`TauCeti.SmoothForm.coe_mem_homologicallyTrivialStabilizer_of_joined`). When the action of
$`\operatorname{Diff}(M)` on $`H_m(M; R)` is locally constant, the kernel is moreover open and
closed in the stabilizer
({forward}`TauCeti.SmoothForm.isClopen_homologicallyTrivialStabilizer_of_isLocallyConstant`), so it
contains the identity component of the stabilizer
({forward}`TauCeti.SmoothForm.coe_mem_homologicallyTrivialStabilizer_of_mem_connectedComponent`).
The factor swap is never in it: for a compact connected oriented manifold $`M` of positive dimension
$`n`, the swap of $`M \times M` exchanges the images of the fundamental class $`[M]` under the
inclusions of the two factors, which differ in $`H_n(M \times M; \mathbb{Z})`
({forward}`TauCeti.HomologicalOrientation.prodComm_notMem_homologicallyTrivialStabilizer`). The case
$`S^2 \times S^2` is in {module -checked}`TauCeti.Geometry.Diffeomorphism.Sphere.HomologyAction`.

The kernel depends on the coefficients only up to isomorphism
({forward}`TauCeti.SmoothForm.homologicallyTrivialStabilizer_congr`). When $`H_m(M; \mathbb{Z})` is
torsion-free (equivalently, flat over $`\mathbb{Z}`), it is also the kernel of the action on real
homology ({forward}`TauCeti.SmoothForm.homologicallyTrivialStabilizer_eq_of_flat`), which is how
cohomological computations over $`\mathbb{R}`, such as those with de Rham classes, determine $`G_0`.

## Main definitions

* {forward}`TauCeti.SmoothForm.homologicallyTrivialStabilizer` of σ, R and m: the diffeomorphisms
  preserving $`\sigma` and acting trivially on $`H_m(M; R)`.

## Main results

* {forward}`Diffeomorph.singularHomologyAction_toHomeomorphHom_eq_one_of_joined`: diffeomorphisms
  joined to the identity in $`\operatorname{Diff}(M)` act trivially on singular homology.
* {forward}`Diffeomorph.singularHomologyAction_toHomeomorphHom_prodComm_ne_one`,
  {forward}`Diffeomorph.not_joined_one_prodComm`: the factor swap of $`M \times M` acts nontrivially
  on homology, so it is not joined to the identity.
* {forward}`TauCeti.SmoothForm.coe_mem_homologicallyTrivialStabilizer_of_joined`: the identity path
  component of the stabilizer of $`\sigma` acts trivially on homology.
* {forward}`TauCeti.SmoothForm.isClopen_homologicallyTrivialStabilizer_of_isLocallyConstant`,
  {forward}`TauCeti.SmoothForm.coe_mem_homologicallyTrivialStabilizer_of_mem_connectedComponent`:
  when the action on homology is locally constant, the homologically trivial stabilizer is open and
  closed in the stabilizer, and contains its identity component.
* {forward}`TauCeti.SmoothForm.prodComm_notMem_homologicallyTrivialStabilizer`,
  {forward}`TauCeti.HomologicalOrientation.prodComm_notMem_homologicallyTrivialStabilizer`: the
  factor swap acts nontrivially on homology.
* {forward}`TauCeti.SmoothForm.homologicallyTrivialStabilizer_eq_of_forall_iff`: the homologically
  trivial stabilizers for two coefficient modules agree when the two actions make the same
  identifications.
* {forward}`TauCeti.SmoothForm.homologicallyTrivialStabilizer_congr`,
  {forward}`TauCeti.SmoothForm.homologicallyTrivialStabilizer_eq_of_flat`: the homologically trivial
  stabilizer is unchanged by an isomorphism of coefficients, and by a flat change of rings with
  $`R \to S` injective when the homology is flat.

## References

* M. Gromov, _Pseudo holomorphic curves in symplectic manifolds_, Invent. Math. *82* (1985),
  307–347, §2.4 (the symplectomorphism group of $`S^2 \times S^2`).
* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, 2nd ed., AMS
  Colloquium Publications *52* (2012), §9.5.
-/

public section

open scoped Manifold ContDiff TauCeti.ManifoldWeakWhitney TauCeti.DiffeomorphWeakWhitney

universe u

namespace Diffeomorph

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ∞ω}
  {k : Type u} [Ring k] {R : ModuleCat.{u} k} {m : ℕ}

/-- A diffeomorphism acts on singular homology by the map induced by its underlying continuous
map. -/
theorem singularHomologyAction_toHomeomorphHom_apply (φ : M ≃ₘ^n⟮I, I⟯ M)
    (x : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} k) m).obj R).obj
      (TopCat.of M)) :
    Homeomorph.singularHomologyAction R m (toHomeomorphHom φ) x =
      (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} k) m).obj R).map
        (TopCat.ofHom ⟨φ, φ.continuous⟩)).hom x := by
  have hφ : φ.toHomeomorph.toContinuousMap = ⟨φ, φ.continuous⟩ :=
    ContinuousMap.ext fun x ↦ by simp
  rw [Homeomorph.singularHomologyAction_apply, toHomeomorphHom_apply, hφ]

/-- *The factor swap acts nontrivially on homology.* If {lean}`M` is nonempty and has nontrivial
singular homology $`H_m(M; R)` in a positive degree {lean}`m`, the factor swap of $`M \times M` acts
nontrivially on $`H_m(M \times M; R)`. -/
theorem singularHomologyAction_toHomeomorphHom_prodComm_ne_one [Nonempty M] (hm : m ≠ 0)
    [Nontrivial (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} k) m).obj R).obj
      (TopCat.of M))] :
    Homeomorph.singularHomologyAction R m (toHomeomorphHom (Diffeomorph.prodComm I I M M n)) ≠
      1 := by
  rw [toHomeomorphHom_apply, toHomeomorph_prodComm]
  exact Homeomorph.singularHomologyAction_prodComm_ne_one R m hm

variable [LocallyCompactSpace E] [CompactSpace M] [IsManifold I n M]

/-- *Diffeomorphisms isotopic to the identity act trivially on singular homology.* On a compact
manifold, a diffeomorphism joined to the identity by a path in $`\operatorname{Diff}(M)` (for the
weak Whitney topology) is homotopic to the identity through evaluation along the path, so it induces
the identity on $`H_m(M; R)`. -/
theorem singularHomologyAction_toHomeomorphHom_eq_one_of_joined {φ : M ≃ₘ^n⟮I, I⟯ M}
    (h : Joined 1 φ) : Homeomorph.singularHomologyAction R m (toHomeomorphHom φ) = 1 := by
  refine Homeomorph.singularHomologyAction_eq_one_of_homotopic ⟨?_⟩
  let γ := h.somePath
  exact
    { toFun := fun p ↦ γ p.fst p.snd
      continuous_toFun := by fun_prop
      map_zero_left := fun x ↦ by simp [γ, one_def]
      map_one_left := fun x ↦ by simp [γ, toHomeomorphHom_apply] }

/-- *The factor swap is not isotopic to the identity.* If the compact manifold {lean}`M` is nonempty
and has nontrivial singular homology $`H_m(M; R)` in a positive degree {lean}`m`, the swap
$`(x, y) \mapsto (y, x)` of $`M \times M` is not joined to the identity in
$`\operatorname{Diff}(M \times M)`, since it acts nontrivially on $`H_m(M \times M; R)`. -/
theorem not_joined_one_prodComm [Nonempty M] (hm : m ≠ 0)
    [Nontrivial (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} k) m).obj R).obj
      (TopCat.of M))] :
    ¬ Joined 1 (Diffeomorph.prodComm I I M M n) := fun h ↦
  singularHomologyAction_toHomeomorphHom_prodComm_ne_one (R := R) hm
    (singularHomologyAction_toHomeomorphHom_eq_one_of_joined h)

end Diffeomorph

namespace TauCeti.SmoothForm

open Diffeomorph

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {j : ℕ}
  {k : Type u} [Ring k] {R : ModuleCat.{u} k} {m : ℕ}

variable (σ : SmoothForm I M F j) (R m) in
/-- The *homologically trivial stabilizer* of a smooth form {lean}`σ`: the diffeomorphisms
preserving {lean}`σ` that act trivially on $`H_m(M; R)`, the kernel of the action of the stabilizer
{lean}`diffeomorphStabilizer σ` on $`H_m(M; R)`. For a symplectic form $`\omega` on a four-manifold,
$`m = 2` and $`R = \mathbb{Z}`, this is the group $`G_0` of symplectomorphisms acting trivially on
$`H_2(M; \mathbb{Z})`. -/
noncomputable def homologicallyTrivialStabilizer : Subgroup (M ≃ₘ⟮I, I⟯ M) :=
  diffeomorphStabilizer σ ⊓
    ((Homeomorph.singularHomologyAction R m).comp (toHomeomorphHom (n := ∞))).ker

variable {σ : SmoothForm I M F j}

/-- A diffeomorphism lies in the homologically trivial stabilizer of {lean}`σ` exactly when it
preserves {lean}`σ` and acts trivially on $`H_m(M; R)`. -/
@[simp]
theorem mem_homologicallyTrivialStabilizer {φ : M ≃ₘ⟮I, I⟯ M} :
    φ ∈ σ.homologicallyTrivialStabilizer R m ↔
      φ ∈ diffeomorphStabilizer σ ∧
        Homeomorph.singularHomologyAction R m (toHomeomorphHom φ) = 1 :=
  Iff.rfl

/-- The homologically trivial stabilizer of {lean}`σ` is contained in the stabilizer of {lean}`σ`.
-/
theorem homologicallyTrivialStabilizer_le_diffeomorphStabilizer :
    σ.homologicallyTrivialStabilizer R m ≤ diffeomorphStabilizer σ :=
  inf_le_left

/-- The homologically trivial stabilizer is a normal subgroup of the stabilizer, being the kernel
of its action on $`H_m(M; R)`. -/
instance normal_homologicallyTrivialStabilizer_subgroupOf :
    ((σ.homologicallyTrivialStabilizer R m).subgroupOf (diffeomorphStabilizer σ)).Normal := by
  rw [homologicallyTrivialStabilizer, Subgroup.inf_subgroupOf_left]
  exact Subgroup.normal_subgroupOf

/-- The homologically trivial stabilizers for two coefficient modules {lean}`R` and {lean}`R'` agree
when any two homeomorphisms of {lean}`M` act in the same way on $`H_m(M; R)` exactly when they act
in the same way on $`H_m(M; R')`. -/
theorem homologicallyTrivialStabilizer_eq_of_forall_iff {k' : Type u} [Ring k']
    {R' : ModuleCat.{u} k'}
    (h : ∀ φ ψ : M ≃ₜ M, Homeomorph.singularHomologyAction R m φ =
        Homeomorph.singularHomologyAction R m ψ ↔
      Homeomorph.singularHomologyAction R' m φ = Homeomorph.singularHomologyAction R' m ψ) :
    σ.homologicallyTrivialStabilizer R m = σ.homologicallyTrivialStabilizer R' m := by
  ext φ
  simp only [mem_homologicallyTrivialStabilizer]
  rw [← map_one (Homeomorph.singularHomologyAction R m),
    ← map_one (Homeomorph.singularHomologyAction R' m), h]

/-- *The homologically trivial stabilizer depends on the coefficients only up to isomorphism.* For
isomorphic coefficient modules $`R \cong R'`, the diffeomorphisms preserving {lean}`σ` and acting
trivially on $`H_m(M; R)` are those acting trivially on $`H_m(M; R')`. -/
theorem homologicallyTrivialStabilizer_congr {R' : ModuleCat.{u} k} (e : R ≅ R') :
    σ.homologicallyTrivialStabilizer R m = σ.homologicallyTrivialStabilizer R' m :=
  homologicallyTrivialStabilizer_eq_of_forall_iff
    (Homeomorph.singularHomologyAction_eq_iff_of_iso e)

/-- *Integral and real homologically trivial stabilizers agree without torsion.* Let {lean}`S` be a
flat {lean}`R`-algebra with $`R \to S` injective, such as $`\mathbb{R}` over $`\mathbb{Z}`. If
$`H_m(M; R)` is a flat {lean}`R`-module, for instance a free one, a diffeomorphism preserving
{lean}`σ` acts trivially on $`H_m(M; S)` exactly when it acts trivially on $`H_m(M; R)`. -/
theorem homologicallyTrivialStabilizer_eq_of_flat {R S : Type u} [CommRing R] [CommRing S]
    [Algebra R S] [Module.Flat R S] [FaithfulSMul R S]
    [Module.Flat R
      (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} R) m).obj
        (ModuleCat.of R R)).obj (TopCat.of M))] :
    σ.homologicallyTrivialStabilizer (ModuleCat.of S S) m =
      σ.homologicallyTrivialStabilizer (ModuleCat.of R R) m :=
  homologicallyTrivialStabilizer_eq_of_forall_iff
    (Homeomorph.singularHomologyAction_eq_iff_of_flat (R := R) m)

/-- *The factor swap acts nontrivially on homology.* If the manifold {lean}`M` is nonempty and has
nontrivial homology $`H_m(M; R)` in a positive degree {lean}`m`, then for every smooth form
{lean}`σ` on $`M \times M`, the swap $`(x, y) \mapsto (y, x)` does not lie in the homologically
trivial stabilizer of {lean}`σ`, whether or not it preserves {lean}`σ`. -/
theorem prodComm_notMem_homologicallyTrivialStabilizer [Nonempty M] (hm : m ≠ 0)
    [Nontrivial (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} k) m).obj R).obj
      (TopCat.of M))] (σ : SmoothForm (I.prod I) (M × M) F j) :
    Diffeomorph.prodComm I I M M ∞ ∉ σ.homologicallyTrivialStabilizer R m := fun h ↦
  singularHomologyAction_toHomeomorphHom_prodComm_ne_one hm
    (mem_homologicallyTrivialStabilizer.mp h).right

variable [CompactSpace M]

variable (σ) in
/-- *The homologically trivial stabilizer is open and closed when the action is locally constant.*
On a compact manifold {lean}`M`, if the action of the diffeomorphisms of {lean}`M` on $`H_m(M; R)`
is locally constant for the weak Whitney topology, then for every smooth form {lean}`σ` the
diffeomorphisms preserving {lean}`σ` and acting trivially on $`H_m(M; R)` form an open and closed
subgroup of the stabilizer of {lean}`σ`. -/
theorem isClopen_homologicallyTrivialStabilizer_of_isLocallyConstant
    (h : IsLocallyConstant fun φ : M ≃ₘ⟮I, I⟯ M ↦
      Homeomorph.singularHomologyAction R m (toHomeomorphHom φ)) :
    IsClopen (((σ.homologicallyTrivialStabilizer R m).subgroupOf (diffeomorphStabilizer σ) :
      Subgroup (diffeomorphStabilizer σ)) : Set (diffeomorphStabilizer σ)) := by
  convert (h.comp_continuous continuous_subtypeVal).isClopen_fiber 1 using 1
  ext φ
  simp [Subgroup.mem_subgroupOf, φ.property]

/-- *The identity component of the stabilizer acts trivially on homology when the action is locally
constant.* On a compact manifold {lean}`M`, if the action of the diffeomorphisms of {lean}`M` on
$`H_m(M; R)` is locally constant for the weak Whitney topology, then a diffeomorphism in the
connected component of the identity of the stabilizer of {lean}`σ` acts trivially on $`H_m(M; R)`.
-/
theorem coe_mem_homologicallyTrivialStabilizer_of_mem_connectedComponent
    (h : IsLocallyConstant fun φ : M ≃ₘ⟮I, I⟯ M ↦
      Homeomorph.singularHomologyAction R m (toHomeomorphHom φ))
    {φ : diffeomorphStabilizer σ} (hφ : φ ∈ connectedComponent 1) :
    (φ : M ≃ₘ⟮I, I⟯ M) ∈ σ.homologicallyTrivialStabilizer R m :=
  Subgroup.mem_subgroupOf.1 <|
    (isClopen_homologicallyTrivialStabilizer_of_isLocallyConstant σ h).connectedComponent_subset
      (one_mem _) hφ

variable [LocallyCompactSpace E]

/-- *The identity path component of the stabilizer acts trivially on homology.* On a compact
manifold, a diffeomorphism joined to the identity by a path of diffeomorphisms preserving {lean}`σ`,
for the weak Whitney topology, lies in the homologically trivial stabilizer of {lean}`σ`. -/
theorem coe_mem_homologicallyTrivialStabilizer_of_joined {φ : diffeomorphStabilizer σ}
    (h : Joined 1 φ) : (φ : M ≃ₘ⟮I, I⟯ M) ∈ σ.homologicallyTrivialStabilizer R m :=
  ⟨φ.property, singularHomologyAction_toHomeomorphHom_eq_one_of_joined
    (h.map (f := ((↑) : diffeomorphStabilizer σ → M ≃ₘ⟮I, I⟯ M)) continuous_subtypeVal)⟩

end TauCeti.SmoothForm

namespace TauCeti.HomologicalOrientation

open SmoothForm

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [ConnectedSpace M] {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {j : ℕ}

/-- *The factor swap of the square of a closed oriented manifold acts nontrivially on
$`H_n(M \times M; \mathbb{Z})`, $`n = \dim M`.* For a compact connected oriented manifold {lean}`M`
of positive dimension {lean}`n` and every smooth form {lean}`σ` on $`M \times M`, the swap
$`(x, y) \mapsto (y, x)` does not lie in the homologically trivial stabilizer of {lean}`σ` for
$`H_n(M \times M; \mathbb{Z})`: it exchanges the images of the fundamental class $`[M]` under the
inclusions of the two factors. -/
theorem prodComm_notMem_homologicallyTrivialStabilizer (o : HomologicalOrientation M E n)
    (hn : Module.finrank ℝ E = n) (hn0 : n ≠ 0)
    (σ : SmoothForm (𝓘(ℝ, E).prod 𝓘(ℝ, E)) (M × M) F j) :
    Diffeomorph.prodComm 𝓘(ℝ, E) 𝓘(ℝ, E) M M ∞ ∉
      σ.homologicallyTrivialStabilizer (ModuleCat.of ℤ (ULift.{0} ℤ)) n :=
  have : Nonempty M := ConnectedSpace.toNonempty
  have : Nontrivial (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M)) := o.nontrivial_singularHomology hn
  SmoothForm.prodComm_notMem_homologicallyTrivialStabilizer hn0 σ

end TauCeti.HomologicalOrientation
