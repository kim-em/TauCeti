/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.SpinStructure.Spinor
import TauCeti.LinearAlgebra.Alternating.TopDegree
import TauCeti.Topology.FiberBundle.Prod
import TauCeti.Topology.VectorBundle.Hom
import scripts.DocRoles

set_option doc.verso true

/-!
# The splitting of a half-spinor bundle by a nonvanishing section

Let $`s` be a $`\mathrm{Spin}^c` structure of rank four whose half-spinor bundle $`W^{\varepsilon}`
({name}`TauCeti.SpinCStructure.halfSpinorBundle`) has complex rank two, with determinant line $`L`
({name}`TauCeti.SpinCStructure.determinantLine`), and let $`\omega` be a nonzero alternating form on
the model half-spinors, so that $`(\psi_1, \psi_2) \mapsto \omega(\psi_1, \psi_2)` descends to the
alternating map $`W^{\varepsilon}_x \times W^{\varepsilon}_x \to L_x` identifying
$`\bigwedge^2 W^{\varepsilon}_x` with $`L_x`
({name}`TauCeti.SpinCStructure.halfSpinorDetAlternatingMap`,
{name}`TauCeti.SpinCStructure.exteriorPowerHalfSpinorEquiv`). This file shows that a nonzero vector
$`v \in W^{\varepsilon}_x` splits the fibre as $`W^{\varepsilon}_x \simeq \mathbb{C} \oplus L_x`,
the line spanned by $`v` and its complement:

$`\psi \mapsto (\langle v, \psi \rangle, \omega(v, \psi))`

is a complex linear isomorphism $`W^{\varepsilon}_x \simeq \mathbb{C} \times L_x`
({forward}`TauCeti.SpinCStructure.halfSpinorEquivProd`). It sends $`v` to $`(\|v\|^2, 0)`
({forward}`TauCeti.SpinCStructure.halfSpinorEquivProd_self`). The second component vanishes exactly
on the line of $`v`, because a nonzero alternating form of degree two on a space of dimension two
vanishes on $`(v, \psi)` only when $`\psi` is a multiple of $`v`
({forward}`TauCeti.SpinCStructure.halfSpinorDetAlternatingMap_eq_zero_iff`, from
{name}`AlternatingMap.map_eq_zero_iff_exists_smul_eq`), and the first vanishes on the orthogonal
complement of $`v`; so the map is injective, and both sides have complex dimension two.

A nowhere-vanishing section $`u` of $`W^{\varepsilon}` thus splits every fibre as
$`\mathbb{C} \oplus L`, and when $`u` is continuous the two components of the splittings by its
values are continuous on the total space of $`W^{\varepsilon}`
({forward}`TauCeti.SpinCStructure.continuous_fst_halfSpinorEquivProd`,
{forward}`TauCeti.SpinCStructure.continuous_snd_halfSpinorEquivProd`). Since the fibres are
finite-dimensional, the inverse of a continuous family of fibrewise linear isomorphisms is
continuous as well ({name}`TauCeti.bundleHomeomorph`), so the splittings form an isomorphism of
topological vector bundles $`W^{\varepsilon} \simeq 1 \oplus L` onto the sum of the trivial line
bundle and the determinant line ({forward}`TauCeti.SpinCStructure.halfSpinorProdHomeomorph`). On
sections this says that a section $`\psi` of $`W^{\varepsilon}` is continuous exactly when its
components $`\langle u, \psi \rangle` and $`\omega(u, \psi)` are
({forward}`TauCeti.SpinCStructure.continuous_totalSpaceMk_iff_halfSpinorEquivProd`), and that a
continuous function $`a` and a continuous section $`l` of $`L` give the continuous section of
$`W^{\varepsilon}` with components $`(a, l)`
({forward}`TauCeti.SpinCStructure.continuous_halfSpinorEquivProd_symm`).

The inverse sends $`(a, 0)` to $`(a / \|v\|^2) \cdot v`
({forward}`TauCeti.SpinCStructure.halfSpinorEquivProd_symm_mk_zero`), so every $`\psi` decomposes as
$`\psi = (\langle v, \psi \rangle / \|v\|^2) v + \beta` with $`\beta` in the complementary summand
({forward}`TauCeti.SpinCStructure.smul_add_halfSpinorEquivProd_symm_zero`).

For the canonical $`\mathrm{Spin}^c` structure of an almost Hermitian four-manifold and its
canonical spinor $`u_0`, this splits each fibre $`W^+_x` as $`\mathbb{C} \oplus K^{-1}_x`, the line
spanned by $`u_0(x)` and the fibre of the anticanonical line, in which Taubes writes a positive
spinor as $`\alpha u_0 + \beta`
({name (scope := "TauCeti.Analysis.PDE.SeibergWitten.Bundle.CanonicalSpinor")}`TauCeti.OrthonormalFrameBundle.canonicalHalfSpinorEquivProd`,
in {module -checked}`TauCeti.Analysis.PDE.SeibergWitten.Bundle.CanonicalSpinor`), and the bundle
isomorphism $`W^+ \simeq 1 \oplus K^{-1}`
({name (scope := "TauCeti.Analysis.PDE.SeibergWitten.Bundle.CanonicalSpinor")}`TauCeti.OrthonormalFrameBundle.canonicalHalfSpinorProdHomeomorph`).

## Main definitions

* {forward}`TauCeti.SpinCStructure.halfSpinorEquivProd`: the isomorphism
  $`W^{\varepsilon}_x \simeq \mathbb{C} \times L_x`,
  $`\psi \mapsto (\langle v, \psi \rangle, \omega(v, \psi))`, of a nonzero vector
  $`v \in W^{\varepsilon}_x`.
* {forward}`TauCeti.SpinCStructure.halfSpinorProdHomeomorph`: the bundle isomorphism
  $`W^{\varepsilon} \simeq 1 \oplus L` given by a continuous nowhere-vanishing section.

## Main results

* {forward}`TauCeti.SpinCStructure.halfSpinorDetAlternatingMap_eq_zero_iff`: $`\omega(v, \psi) = 0`
  for a nonzero $`v` exactly when $`\psi` is a multiple of $`v`.
* {forward}`TauCeti.SpinCStructure.halfSpinorEquivProd_apply`,
  {forward}`TauCeti.SpinCStructure.halfSpinorEquivProd_self`: the formula of the splitting, and its
  value $`(\|v\|^2, 0)` on $`v`.
* {forward}`TauCeti.SpinCStructure.halfSpinorEquivProd_symm_mk_zero`,
  {forward}`TauCeti.SpinCStructure.smul_add_halfSpinorEquivProd_symm_zero`: the inverse on the
  trivial summand, and the decomposition $`\psi = (\langle v, \psi \rangle / \|v\|^2) v + \beta`.
* {forward}`TauCeti.SpinCStructure.continuous_fst_halfSpinorEquivProd`,
  {forward}`TauCeti.SpinCStructure.continuous_snd_halfSpinorEquivProd`: for a continuous
  nowhere-vanishing section, continuity of the two components on total spaces.
* {forward}`TauCeti.SpinCStructure.continuous_totalSpaceMk_halfSpinorEquivProd`: for a continuous
  nowhere-vanishing section, continuity of the splitting from the total space of $`W^{\varepsilon}`
  to that of $`1 \oplus L`.
* {forward}`TauCeti.SpinCStructure.continuous_totalSpaceMk_iff_halfSpinorEquivProd`,
  {forward}`TauCeti.SpinCStructure.continuous_halfSpinorEquivProd_symm`: a section is continuous
  exactly when its two components are, and continuous components give a continuous section.

## References

* H. B. Lawson and M.-L. Michelsohn, _Spin Geometry_, Princeton University Press, 1989,
  Appendix D.
* C. Okonek and A. Teleman, _Seiberg–Witten invariants and the Van de Ven conjecture_, 1995, §5.
-/

public section

noncomputable section

open Bundle Module Module.End TauCeti CliffordAlgebra TauCeti.CliffordAlgebra
open scoped InnerProductSpace

universe w

namespace TauCeti.SpinCStructure

variable {X : Type*} [TopologicalSpace X] {F : Type*} {E : X → Type w}
  [TopologicalSpace (TotalSpace F E)]
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [Fact (finrank ℝ V = 4)] {Q : QuadraticForm ℝ V}
  {o : Orientation ℝ V (Fin 4)} {hQ : ∀ v, Q v = -‖v‖ ^ 2}
  {b : OrthonormalBasis (Fin 4) ℝ V}
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W}
  {hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v)} {ε : ℂ}
  {h₂ : finrank ℂ (eigenspace (ρ (chirality Q o)) ε) = 2} {s : SpinCStructure F E 4}
  {ω : o.HalfSpinModel hQ b ρ hρ ε [⋀^Fin 2]→ₗ[ℂ] ℂ} {u : ∀ x, s.halfSpinorBundle o hQ b ρ hρ ε x}

/-- The proof that the standard form on `ℝ⁴` is nonzero, on which `Spinᶜ(4)` depends. -/
local notation "hpos" => QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm 4 0)
local notation "SpinC" => spinCGroup (realCliffordForm 4 0) hpos

/-- *The determinant pairing vanishes exactly on parallel pairs.* For a nonzero alternating form
{lean}`ω` on the model half-spinors of complex dimension two and a nonzero
$`v \in W^{\varepsilon}_x`, the determinant pairing $`\omega(v, \psi) \in L_x` vanishes exactly when
{lean}`ψ` is a multiple of {lean}`v`. -/
theorem halfSpinorDetAlternatingMap_eq_zero_iff (hω : ω ≠ 0) {x : X}
    {v : s.halfSpinorBundle o hQ b ρ hρ ε x} (hv : v ≠ 0) (ψ : s.halfSpinorBundle o hQ b ρ hρ ε x) :
    s.halfSpinorDetAlternatingMap h₂ ω x ![v, ψ] = 0 ↔ ∃ a : ℂ, a • v = ψ := by
  obtain ⟨p⟩ := s.nonempty_P x
  have hmk := (AssociatedBundle.mk_bijective (G := SpinC) (F := o.HalfSpinModel hQ b ρ hρ ε) p).1
  obtain ⟨v, rfl⟩ := (AssociatedBundle.mk_bijective (G := SpinC) p).2 v
  obtain ⟨φ, rfl⟩ := (AssociatedBundle.mk_bijective (G := SpinC) p).2 ψ
  have hv₀ : v ≠ 0 := by
    rintro rfl
    exact hv (AssociatedBundle.mk_zero (G := SpinC) p)
  -- Read the pairing in the frame `p`, where it is the model form `ω`.
  rw [halfSpinorDetAlternatingMap_mk_mk, ← AssociatedBundle.mk_zero (G := SpinC) p,
    (AssociatedBundle.mk_bijective (G := SpinC) p).1.eq_iff, LinearIsometryEquiv.map_eq_zero_iff,
    AlternatingMap.map_eq_zero_iff_exists_smul_eq
      (Orientation.HalfSpinModel.toEigenspace.finrank_eq.trans h₂) hω hv₀]
  simp only [← AssociatedBundle.mk_smul_scalar, hmk.eq_iff]

variable (h₂ s ω) in
/-- The continuous linear map $`\psi \mapsto (\langle v, \psi \rangle, \omega(v, \psi))` underlying
{forward}`TauCeti.SpinCStructure.halfSpinorEquivProd`. -/
private def halfSpinorProdMap {x : X} (v : s.halfSpinorBundle o hQ b ρ hρ ε x) :
    s.halfSpinorBundle o hQ b ρ hρ ε x →L[ℂ] ℂ × s.determinantLine x :=
  (innerSL ℂ v).prod (AssociatedBundle.bilinearMap (P := s.P) (halfSpinorDetPairing ω)
    (halfSpinorDetPairing_smul_smul h₂ ω) x v)

private theorem halfSpinorProdMap_apply {x : X} (v ψ : s.halfSpinorBundle o hQ b ρ hρ ε x) :
    halfSpinorProdMap h₂ s ω v ψ = (⟪v, ψ⟫_ℂ, s.halfSpinorDetAlternatingMap h₂ ω x ![v, ψ]) := by
  rw [halfSpinorProdMap, ContinuousLinearMap.prod_apply, innerSL_apply_apply,
    bilinearMap_halfSpinorDetPairing_apply]

private theorem injective_halfSpinorProdMap (hω : ω ≠ 0) {x : X}
    {v : s.halfSpinorBundle o hQ b ρ hρ ε x} (hv : v ≠ 0) :
    Function.Injective (halfSpinorProdMap h₂ s ω v) := by
  refine (injective_iff_map_eq_zero _).2 fun ψ hψ ↦ ?_
  rw [halfSpinorProdMap_apply, Prod.mk_eq_zero] at hψ
  obtain ⟨a, rfl⟩ := (halfSpinorDetAlternatingMap_eq_zero_iff hω hv ψ).1 hψ.2
  rw [inner_smul_right] at hψ
  rw [(mul_eq_zero.1 hψ.1).resolve_right (inner_self_ne_zero.2 hv), zero_smul]

private theorem bijective_halfSpinorProdMap (hω : ω ≠ 0) {x : X}
    {v : s.halfSpinorBundle o hQ b ρ hρ ε x} (hv : v ≠ 0) :
    Function.Bijective (halfSpinorProdMap h₂ s ω v :
      s.halfSpinorBundle o hQ b ρ hρ ε x →ₗ[ℂ] ℂ × s.determinantLine x) := by
  refine ⟨injective_halfSpinorProdMap hω hv,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).1
      (injective_halfSpinorProdMap hω hv)⟩
  rw [finrank_halfSpinorBundle, h₂, Module.finrank_prod, finrank_self, finrank_determinantLine]

variable (h₂ s) in
/-- *The splitting of a half-spinor fibre by a nonzero vector.* For a $`\mathrm{Spin}^c` structure
of rank four whose half-spinors have complex rank two, a nonzero alternating form {lean}`ω` on the
model half-spinors and a nonzero $`v \in W^{\varepsilon}_x`, the complex linear isomorphism
$`W^{\varepsilon}_x \simeq \mathbb{C} \times L_x`,
$`\psi \mapsto (\langle v, \psi \rangle, \omega(v, \psi))`
({forward}`TauCeti.SpinCStructure.halfSpinorEquivProd_apply`), onto the trivial line and the
determinant line. Applied to the values of a continuous nowhere-vanishing section, its components
are continuous on total spaces
({forward}`TauCeti.SpinCStructure.continuous_fst_halfSpinorEquivProd`,
{forward}`TauCeti.SpinCStructure.continuous_snd_halfSpinorEquivProd`). -/
def halfSpinorEquivProd (hω : ω ≠ 0) {x : X} {v : s.halfSpinorBundle o hQ b ρ hρ ε x}
    (hv : v ≠ 0) : s.halfSpinorBundle o hQ b ρ hρ ε x ≃L[ℂ] ℂ × s.determinantLine x :=
  (LinearEquiv.ofBijective (halfSpinorProdMap h₂ s ω v : _ →ₗ[ℂ] _)
    (bijective_halfSpinorProdMap hω hv)).toContinuousLinearEquiv

/-- The splitting by {lean}`v` sends {lean}`ψ` to $`(\langle v, \psi \rangle, \omega(v, \psi))`. -/
@[simp]
theorem halfSpinorEquivProd_apply (hω : ω ≠ 0) {x : X} {v : s.halfSpinorBundle o hQ b ρ hρ ε x}
    (hv : v ≠ 0) (ψ : s.halfSpinorBundle o hQ b ρ hρ ε x) :
    s.halfSpinorEquivProd h₂ hω hv ψ =
      (⟪v, ψ⟫_ℂ, s.halfSpinorDetAlternatingMap h₂ ω x ![v, ψ]) := by
  simp only [halfSpinorEquivProd, LinearEquiv.coe_toContinuousLinearEquiv',
    LinearEquiv.ofBijective_apply, ContinuousLinearMap.coe_coe, halfSpinorProdMap_apply]

/-- *The vector spans the trivial summand*: the splitting by {lean}`v` sends {lean}`v` to
$`(\|v\|^2, 0)`. -/
theorem halfSpinorEquivProd_self (hω : ω ≠ 0) {x : X} {v : s.halfSpinorBundle o hQ b ρ hρ ε x}
    (hv : v ≠ 0) : s.halfSpinorEquivProd h₂ hω hv v = ((‖v‖ : ℂ) ^ 2, 0) := by
  rw [halfSpinorEquivProd_apply,
    (s.halfSpinorDetAlternatingMap h₂ ω x).map_eq_zero_of_eq ![v, v] (i := 0) (j := 1) rfl
      zero_ne_one]
  simp

/-- *The inverse of the splitting on the trivial summand*: the splitting by {lean}`v` sends
$`(a / \|v\|^2) \cdot v` to $`(a, 0)`. -/
@[simp]
theorem halfSpinorEquivProd_symm_mk_zero (hω : ω ≠ 0) {x : X}
    {v : s.halfSpinorBundle o hQ b ρ hρ ε x} (hv : v ≠ 0) (a : ℂ) :
    (s.halfSpinorEquivProd h₂ hω hv).symm (a, 0) = (a / (‖v‖ : ℂ) ^ 2) • v := by
  rw [ContinuousLinearEquiv.symm_apply_eq, map_smul, halfSpinorEquivProd_self]
  simp [hv]

/-- *The inverse of the splitting, trivial component*:
{lean}`(s.halfSpinorEquivProd h₂ hω hv).symm z` has inner product {lean}`z.1` with {lean}`v`; in
particular the complementary summand $`\operatorname{symm}(0, l)` is orthogonal to {lean}`v`. -/
@[simp]
theorem inner_halfSpinorEquivProd_symm (hω : ω ≠ 0) {x : X}
    {v : s.halfSpinorBundle o hQ b ρ hρ ε x} (hv : v ≠ 0) (z : ℂ × s.determinantLine x) :
    ⟪v, (s.halfSpinorEquivProd h₂ hω hv).symm z⟫_ℂ = z.1 := by
  simpa using congrArg Prod.fst
    (halfSpinorEquivProd_apply (h₂ := h₂) hω hv ((s.halfSpinorEquivProd h₂ hω hv).symm z)).symm

/-- *The inverse of the splitting, determinant-line component*: the determinant pairing of {lean}`v`
with {lean}`(s.halfSpinorEquivProd h₂ hω hv).symm z` is {lean}`z.2`. -/
@[simp]
theorem halfSpinorDetAlternatingMap_halfSpinorEquivProd_symm (hω : ω ≠ 0) {x : X}
    {v : s.halfSpinorBundle o hQ b ρ hρ ε x} (hv : v ≠ 0) (z : ℂ × s.determinantLine x) :
    s.halfSpinorDetAlternatingMap h₂ ω x ![v, (s.halfSpinorEquivProd h₂ hω hv).symm z] = z.2 := by
  simpa using congrArg Prod.snd
    (halfSpinorEquivProd_apply (h₂ := h₂) hω hv ((s.halfSpinorEquivProd h₂ hω hv).symm z)).symm

/-- *The decomposition along {lean}`v`*: every $`\psi \in W^{\varepsilon}_x` is $`\alpha v + \beta`,
with $`\alpha = \langle v, \psi \rangle / \|v\|^2` and $`\beta` the vector of the complementary
summand whose determinant-line component is $`\omega(v, \psi)`
({name}`TauCeti.SpinCStructure.halfSpinorEquivProd_apply`). -/
theorem smul_add_halfSpinorEquivProd_symm_zero (hω : ω ≠ 0) {x : X}
    {v : s.halfSpinorBundle o hQ b ρ hρ ε x} (hv : v ≠ 0)
    (ψ : s.halfSpinorBundle o hQ b ρ hρ ε x) :
    ((s.halfSpinorEquivProd h₂ hω hv ψ).1 / (‖v‖ : ℂ) ^ 2) • v +
        (s.halfSpinorEquivProd h₂ hω hv).symm (0, (s.halfSpinorEquivProd h₂ hω hv ψ).2) = ψ := by
  apply (s.halfSpinorEquivProd h₂ hω hv).injective
  rw [← halfSpinorEquivProd_symm_mk_zero (h₂ := h₂) hω hv, map_add,
    ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply, Prod.mk_add_mk,
    add_zero, zero_add]

/-- *The trivial component of the splitting is continuous* on the total space of $`W^{\varepsilon}`,
for the splittings by the values of a continuous nowhere-vanishing section {lean}`u`. -/
theorem continuous_fst_halfSpinorEquivProd (hω : ω ≠ 0) (hu : ∀ x, u x ≠ 0)
    (hc : Continuous fun x ↦ TotalSpace.mk' (o.HalfSpinModel hQ b ρ hρ ε) x (u x)) :
    Continuous fun z : TotalSpace (o.HalfSpinModel hQ b ρ hρ ε) (s.halfSpinorBundle o hQ b ρ hρ ε) ↦
      (s.halfSpinorEquivProd h₂ hω (hu z.proj) z.snd).1 := by
  simp only [halfSpinorEquivProd_apply]
  exact (hc.comp (FiberBundle.continuous_proj _ _)).inner_bundle_of_continuousFiberNorm
    continuous_id

/-- *The determinant-line component of the splitting is continuous* from the total space of
$`W^{\varepsilon}` to that of $`L`, for the splittings by the values of a continuous
nowhere-vanishing section {lean}`u`. -/
theorem continuous_snd_halfSpinorEquivProd (hω : ω ≠ 0) (hu : ∀ x, u x ≠ 0)
    (hc : Continuous fun x ↦ TotalSpace.mk' (o.HalfSpinModel hQ b ρ hρ ε) x (u x)) :
    Continuous fun z : TotalSpace (o.HalfSpinModel hQ b ρ hρ ε) (s.halfSpinorBundle o hQ b ρ hρ ε) ↦
      TotalSpace.mk' (DeterminantModel 4) z.proj
        (s.halfSpinorEquivProd h₂ hω (hu z.proj) z.snd).2 := by
  refine ((hc.comp (FiberBundle.continuous_proj _ _)).associatedBundleBilinearMap
    (halfSpinorDetPairing ω) (halfSpinorDetPairing_smul_smul h₂ ω) (w := fun z ↦ z.snd)
    continuous_id).congr fun z ↦ ?_
  rw [halfSpinorEquivProd_apply, bilinearMap_halfSpinorDetPairing_apply]

/-- *The splitting is continuous on total spaces*: for the splittings by the values of a continuous
nowhere-vanishing section {lean}`u`, the map sending $`\psi \in W^{\varepsilon}_x` to
$`(\langle u(x), \psi \rangle, \omega(u(x), \psi))` in the fibre $`\mathbb{C} \times L_x` of the sum
of the trivial line bundle and the determinant line is continuous from the total space of
$`W^{\varepsilon}` to that of $`1 \oplus L`. -/
theorem continuous_totalSpaceMk_halfSpinorEquivProd (hω : ω ≠ 0) (hu : ∀ x, u x ≠ 0)
    (hc : Continuous fun x ↦ TotalSpace.mk' (o.HalfSpinModel hQ b ρ hρ ε) x (u x)) :
    Continuous fun z : TotalSpace (o.HalfSpinModel hQ b ρ hρ ε) (s.halfSpinorBundle o hQ b ρ hρ ε) ↦
      (⟨z.proj, s.halfSpinorEquivProd h₂ hω (hu z.proj) z.snd⟩ :
        TotalSpace (ℂ × DeterminantModel 4) (Trivial X ℂ ×ᵇ s.determinantLine)) :=
  FiberBundle.Prod.continuous_trivial_prod_iff.2 ⟨FiberBundle.continuous_proj _ _,
    continuous_fst_halfSpinorEquivProd (h₂ := h₂) hω hu hc,
    continuous_snd_halfSpinorEquivProd (h₂ := h₂) hω hu hc⟩

variable (h₂ s) in
/-- *The splitting $`W^{\varepsilon} \simeq 1 \oplus L` of a half-spinor bundle by a
nowhere-vanishing section*, as an isomorphism of topological vector bundles: the homeomorphism of
total spaces that sends $`\psi \in W^{\varepsilon}_x` to
$`(\langle u(x), \psi \rangle, \omega(u(x), \psi))` in the fibre $`\mathbb{C} \times L_x` of the sum
of the trivial line bundle and the determinant line
({forward}`TauCeti.SpinCStructure.halfSpinorProdHomeomorph_apply`). It is the fibrewise splitting
{name}`TauCeti.SpinCStructure.halfSpinorEquivProd` by the values of a continuous nowhere-vanishing
section {lean}`u`; its inverse is continuous because the fibres are finite-dimensional. -/
def halfSpinorProdHomeomorph (hω : ω ≠ 0) (hu : ∀ x, u x ≠ 0)
    (hc : Continuous fun x ↦ TotalSpace.mk' (o.HalfSpinModel hQ b ρ hρ ε) x (u x)) :
    TotalSpace (o.HalfSpinModel hQ b ρ hρ ε) (s.halfSpinorBundle o hQ b ρ hρ ε) ≃ₜ
      TotalSpace (ℂ × DeterminantModel 4) (Trivial X ℂ ×ᵇ s.determinantLine) :=
  bundleHomeomorph (fun x ↦ s.halfSpinorEquivProd h₂ hω (hu x))
    (continuous_totalSpaceMk_halfSpinorEquivProd (h₂ := h₂) hω hu hc)

/-- The bundle isomorphism $`W^{\varepsilon} \simeq 1 \oplus L` is the fibrewise splitting by the
values of {lean}`u`. -/
@[simp]
theorem halfSpinorProdHomeomorph_apply (hω : ω ≠ 0) (hu : ∀ x, u x ≠ 0)
    (hc : Continuous fun x ↦ TotalSpace.mk' (o.HalfSpinModel hQ b ρ hρ ε) x (u x))
    (z : TotalSpace (o.HalfSpinModel hQ b ρ hρ ε) (s.halfSpinorBundle o hQ b ρ hρ ε)) :
    s.halfSpinorProdHomeomorph h₂ hω hu hc z =
      ⟨z.proj, s.halfSpinorEquivProd h₂ hω (hu z.proj) z.snd⟩ :=
  bundleHomeomorph_apply _ _ z

/-- The inverse of the bundle isomorphism $`W^{\varepsilon} \simeq 1 \oplus L` is the inverse of the
fibrewise splitting by the values of {lean}`u`. -/
@[simp]
theorem halfSpinorProdHomeomorph_symm_apply (hω : ω ≠ 0) (hu : ∀ x, u x ≠ 0)
    (hc : Continuous fun x ↦ TotalSpace.mk' (o.HalfSpinModel hQ b ρ hρ ε) x (u x))
    (z : TotalSpace (ℂ × DeterminantModel 4) (Trivial X ℂ ×ᵇ s.determinantLine)) :
    (s.halfSpinorProdHomeomorph h₂ hω hu hc).symm z =
      ⟨z.proj, (s.halfSpinorEquivProd h₂ hω (hu z.proj)).symm z.snd⟩ :=
  bundleHomeomorph_symm_apply _ _ z

/-- *A section of $`W^{\varepsilon}` is continuous exactly when its two components are*: for the
splitting by a continuous nowhere-vanishing section {lean}`u`, a section {lean}`ψ` of
$`W^{\varepsilon}` is continuous if and only if its trivial component
$`x \mapsto \langle u(x), \psi(x) \rangle` is continuous and its component
$`x \mapsto \omega(u x, \psi x)` is a continuous section of the determinant line.
-/
theorem continuous_totalSpaceMk_iff_halfSpinorEquivProd (hω : ω ≠ 0) (hu : ∀ x, u x ≠ 0)
    (hc : Continuous fun x ↦ TotalSpace.mk' (o.HalfSpinModel hQ b ρ hρ ε) x (u x))
    {ψ : ∀ x, s.halfSpinorBundle o hQ b ρ hρ ε x} :
    Continuous (fun x ↦ TotalSpace.mk' (o.HalfSpinModel hQ b ρ hρ ε) x (ψ x)) ↔
      Continuous (fun x ↦ (s.halfSpinorEquivProd h₂ hω (hu x) (ψ x)).1) ∧
        Continuous (fun x ↦ TotalSpace.mk' (DeterminantModel 4) x
          (s.halfSpinorEquivProd h₂ hω (hu x) (ψ x)).2) :=
  (continuous_totalSpaceMk_iff_bundleHomeomorph _
    (continuous_totalSpaceMk_halfSpinorEquivProd (h₂ := h₂) hω hu hc)).trans <|
    FiberBundle.Prod.continuous_trivial_prod_iff.trans (and_iff_right continuous_id)

/-- *Continuous components give a continuous section of $`W^{\varepsilon}`*: for the splitting by a
continuous nowhere-vanishing section {lean}`u`, a continuous function {lean}`a` and a continuous
section {lean}`l` of the determinant line give the continuous section of $`W^{\varepsilon}` with
components $`(a(x), l(x))`, that is, $`(a(x) / \|u(x)\|^2) u(x) + \beta(x)` with $`\beta x` the
vector of the complementary summand of component $`l(x)`
({name}`TauCeti.SpinCStructure.smul_add_halfSpinorEquivProd_symm_zero`). -/
theorem continuous_halfSpinorEquivProd_symm (hω : ω ≠ 0) (hu : ∀ x, u x ≠ 0)
    (hc : Continuous fun x ↦ TotalSpace.mk' (o.HalfSpinModel hQ b ρ hρ ε) x (u x))
    {a : X → ℂ} {l : ∀ x, s.determinantLine x} (ha : Continuous a)
    (hl : Continuous fun x ↦ TotalSpace.mk' (DeterminantModel 4) x (l x)) :
    Continuous fun x ↦ TotalSpace.mk' (o.HalfSpinModel hQ b ρ hρ ε) x
      ((s.halfSpinorEquivProd h₂ hω (hu x)).symm (a x, l x)) :=
  continuous_totalSpaceMk_bundle_symm _
    (continuous_totalSpaceMk_halfSpinorEquivProd (h₂ := h₂) hω hu hc)
    (FiberBundle.Prod.continuous_trivial_prod_iff.2 ⟨continuous_id, ha, hl⟩)

end TauCeti.SpinCStructure
