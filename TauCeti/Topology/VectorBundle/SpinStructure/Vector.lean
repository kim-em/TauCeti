/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.SpinStructure.TwoForm
import TauCeti.Analysis.InnerProductSpace.IsometricSMul
import TauCeti.Analysis.Normed.Module.FiniteDimension.ContinuousSMul
import scripts.DocRoles

set_option doc.verso true

/-!
# The vector bundle of a $`\mathrm{Spin}^c` structure of rank four

Let $`s` be a $`\mathrm{Spin}^c` structure of rank four on a real vector bundle $`E \to X` with
fibre inner products, with principal $`\mathrm{Spin}^c(4)`-bundle $`P`, and fix a model oriented
four-space $`V` with an orthonormal basis $`b`. $`\mathrm{Spin}^c(4)` acts on $`V` by its rotation
$`\pi(g)`, read through $`b` ({name}`TauCeti.SpinCStructure.vectorRepresentation`). This file
constructs the associated real vector bundle

$`\Lambda^1_s = P \times_{\mathrm{Spin}^c(4)} V`

({forward}`TauCeti.SpinCStructure.vectorBundle`) and identifies each of its fibres with the
corresponding fibre of $`E`:

$`E x \simeq \Lambda^1_s x`,  $`v \mapsto [p, \kappa_p v]`

({forward}`TauCeti.SpinCStructure.vectorEquiv`), where $`\kappa_p : E x \simeq V` is the linear
isometry of a point $`p` of $`P` over $`x` ({name}`TauCeti.SpinCStructure.vectorFrame`). The class
does not depend on $`p` ({forward}`TauCeti.SpinCStructure.vectorEquiv_apply`): changing $`p` to
$`p \cdot g` replaces $`\kappa_p` by $`\pi(g)^{-1} \kappa_p`, and
$`[p \cdot g, v] = [p, g \cdot v]`. Both sides carry inner products, the rotations preserve that of
$`V` ({forward}`TauCeti.SpinCStructure.VectorModel.inner_smul_smul`), and the identification is a
linear isometry.

The vector-bundle structure is that of the associated bundle $`\Lambda^1_s`, with its local
trivializations. This is the structure in which maps on vectors built from the frames of $`s`, such
as Clifford multiplication $`c(v) : W^{\varepsilon} \to W^{-\varepsilon}` of the spinor bundles,
have constant coefficients in the associated charts; it is the bundle of vectors counterpart of the
bundle of two-vectors {name}`TauCeti.SpinCStructure.twoFormBundle`. That
{forward (full := TauCeti.SpinCStructure.vectorEquiv)}`vectorEquiv` is a smooth bundle isomorphism
onto $`E` for a smooth structure on $`E` compatible with the frames of $`s` is not established here.

An equivalence $`\varphi : s \simeq t` of $`\mathrm{Spin}^c` structures on $`E` keeps the frames of
$`E`, so the isomorphism $`[p, v] \mapsto [\varphi p, v]` it induces on vector bundles is compatible
with these identifications
({forward}`TauCeti.OrthonormalFrameLift.Equiv.associatedContinuousLinearEquiv_vectorEquiv`).

## Main definitions

* {forward}`TauCeti.SpinCStructure.VectorModel` applied to $`hQ` and $`b`: the model four-space $`V`
  with the action of $`\mathrm{Spin}^c(4)` through its rotation.
* {forward}`TauCeti.SpinCStructure.vectorBundle`: the associated bundle
  $`P \times_{\mathrm{Spin}^c(4)} V`.
* {forward}`TauCeti.SpinCStructure.vectorEquiv`: the linear isometry $`E x \simeq \Lambda^1_s x`.

## Main results

* {forward}`TauCeti.SpinCStructure.VectorModel.toVector_smul`: $`g` acts on the model vectors by
  $`\pi(g)`.
* {forward}`TauCeti.SpinCStructure.vectorEquiv_apply`: $`v \mapsto [p, \kappa_p v]` in every frame
  $`p`.
* {forward}`TauCeti.OrthonormalFrameLift.Equiv.associatedContinuousLinearEquiv_vectorEquiv`:
  equivalences of $`\mathrm{Spin}^c` structures preserve the identification
  $`E x \simeq \Lambda^1_s x`.

## References

* H. B. Lawson and M.-L. Michelsohn, _Spin Geometry_, Princeton University Press, 1989,
  Chapter II, §3 and Appendix D.
* I. Kolář, P. W. Michor, J. Slovák, _Natural Operations in Differential Geometry_, Springer,
  1993, §10.7.
-/

public section

noncomputable section

open Bundle MulOpposite Module TauCeti CliffordAlgebra TauCeti.CliffordAlgebra
open scoped InnerProductSpace

universe w

/-- The proof that the standard form on `ℝ⁴` is nonzero, on which `Spinᶜ(4)` depends. -/
local notation "hpos" => QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm 4 0)
local notation "SpinC" => spinCGroup (realCliffordForm 4 0) hpos

namespace TauCeti.SpinCStructure

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [Fact (finrank ℝ V = 4)] {Q : QuadraticForm ℝ V}
  (hQ : ∀ v, Q v = -‖v‖ ^ 2) (b : OrthonormalBasis (Fin 4) ℝ V)

/-- The dimension {name}`Fact` makes the model four-space finite-dimensional. -/
local instance finiteDimensional_vectorSpace : FiniteDimensional ℝ V :=
  .of_fact_finrank_eq_succ 3

/-- *The model vectors* {lean}`V`, as a type on which $`\mathrm{Spin}^c(4)` acts through its
rotation, compared with the coordinate group through the orthonormal basis $`b`: $`g` acts by
$`\pi(g)` ({forward}`TauCeti.SpinCStructure.VectorModel.toVector_smul`). The form $`Q(v) = -\|v\|^2`
is recorded so that the rotation is defined. -/
@[expose] def VectorModel (_hQ : ∀ v, Q v = -‖v‖ ^ 2) (_b : OrthonormalBasis (Fin 4) ℝ V) :
    Type _ :=
  V

namespace VectorModel

instance instNormedAddCommGroup : NormedAddCommGroup (VectorModel hQ b) :=
  inferInstanceAs (NormedAddCommGroup V)

instance instInnerProductSpace : InnerProductSpace ℝ (VectorModel hQ b) :=
  inferInstanceAs (InnerProductSpace ℝ V)

instance instFiniteDimensional : FiniteDimensional ℝ (VectorModel hQ b) :=
  inferInstanceAs (FiniteDimensional ℝ V)

/-- $`\mathrm{Spin}^c(4)` acts on the model vectors by its rotation $`\pi(g)`. -/
instance instDistribMulAction : DistribMulAction SpinC (VectorModel hQ b) :=
  DistribMulAction.compHom V (vectorRepresentation hQ b)

variable {hQ b}

/-- The model vectors as vectors of {lean}`V`. -/
def toVector : VectorModel hQ b ≃ₗᵢ[ℝ] V :=
  LinearIsometryEquiv.refl ℝ _

omit [Fact (finrank ℝ V = 4)] in
/-- $`g \in \mathrm{Spin}^c(4)` acts on the model vectors by its rotation $`\pi(g)`. -/
@[simp]
theorem toVector_smul (g : SpinC) (v : VectorModel hQ b) :
    toVector (g • v) = vectorRepresentation hQ b g (toVector v) :=
  (rfl)

instance instSMulCommClass : SMulCommClass SpinC ℝ (VectorModel hQ b) where
  smul_comm g c v := toVector.injective (by simp only [toVector_smul, map_smul])

instance instIsIsometricSMul : IsIsometricSMul SpinC (VectorModel hQ b) where
  isometry_smul g := AddMonoidHomClass.isometry_of_norm (DistribSMul.toAddMonoidHom _ g)
    fun v ↦ by
      rw [DistribSMul.toAddMonoidHom_apply, ← toVector.norm_map, toVector_smul,
        ← coe_vectorRepresentationIsometryEquiv, LinearIsometryEquiv.norm_map,
        LinearIsometryEquiv.norm_map]

omit [Fact (finrank ℝ V = 4)] in
/-- $`g \in \mathrm{Spin}^c(4)` acts on the model vectors by the linear isometry $`\pi(g)`, so the
action preserves the inner product. -/
theorem inner_smul_smul (g : SpinC) (v w : VectorModel hQ b) :
    ⟪g • v, g • w⟫_ℝ = ⟪v, w⟫_ℝ :=
  inner_smul_smul_of_isIsometricSMul g v w

instance instContinuousSMul : ContinuousSMul SpinC (VectorModel hQ b) :=
  -- The orbit map `g ↦ g • v` is `g ↦ π(g) v`, read through the isometry `toVector`.
  continuousSMul_of_continuous_smul_apply ℝ fun v ↦
    ((toVector (hQ := hQ) (b := b)).symm.continuous.comp
      (continuous_vectorRepresentation_apply hQ b (toVector v))).congr fun g ↦ by
      rw [Function.comp_apply, ← toVector_smul, LinearIsometryEquiv.symm_apply_apply]

end VectorModel

variable {hQ b}

/-! ### The vector bundle -/

variable {X : Type*} [TopologicalSpace X] {F : Type*} {E : X → Type w}
  [TopologicalSpace (TotalSpace F E)]
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]

variable (hQ b) in
/-- The *vector bundle* $`\Lambda^1_s = P \times_{\mathrm{Spin}^c(4)} V` of a $`\mathrm{Spin}^c`
structure of rank four: the real vector bundle associated to its principal
$`\mathrm{Spin}^c(4)`-bundle by the action of $`\mathrm{Spin}^c(4)` on {lean}`V` through its
rotation. Its fibre over $`x` is identified with $`E x` by
{forward}`TauCeti.SpinCStructure.vectorEquiv`. -/
abbrev vectorBundle (s : SpinCStructure F E 4) : X → Type _ :=
  AssociatedBundle SpinC s.P (VectorModel hQ b)

open VectorModel in
variable (hQ b) in
/-- *The vectors of {lean}`E` as the vector bundle of {lean}`s`*: the linear isometry
$`E x \simeq \Lambda^1_s x`, which in every frame $`p` over {lean}`x` sends $`v` to the class
$`[p, \kappa_p v]` ({forward}`TauCeti.SpinCStructure.vectorEquiv_apply`). It is defined in a chosen
frame. -/
def vectorEquiv (s : SpinCStructure F E 4) (x : X) : E x ≃ₗᵢ[ℝ] s.vectorBundle hQ b x :=
  let p : s.P x := Classical.arbitrary _
  (s.vectorFrame b p).trans
    ((toVector (hQ := hQ) (b := b)).symm.trans (AssociatedBundle.mkLinearIsometryEquiv ℝ SpinC p))

open VectorModel in
/-- *The vectors in a frame*: $`v \mapsto [p, \kappa_p v]` for every point {lean}`p` of the
principal bundle over {lean}`x`. -/
theorem vectorEquiv_apply (s : SpinCStructure F E 4) {x : X} (p : s.P x) (v : E x) :
    s.vectorEquiv hQ b x v =
      AssociatedBundle.mk SpinC p ((toVector (hQ := hQ) (b := b)).symm (s.vectorFrame b p v)) := by
  simp only [vectorEquiv, LinearIsometryEquiv.trans_apply,
    AssociatedBundle.mkLinearIsometryEquiv_apply]
  -- Compare the chosen frame `p₀` with `p = p₀ • g`.
  generalize (Classical.arbitrary (s.P x)) = p₀
  obtain ⟨g, hg⟩ : ∃ g, PrincipalBundle.division SpinC p₀ p = g := ⟨_, rfl⟩
  obtain rfl : op g • p₀ = p := hg ▸ PrincipalBundle.smul_division p₀ p
  rw [AssociatedBundle.mk_smul]
  congr 1
  apply (toVector (hQ := hQ) (b := b)).injective
  rw [toVector_smul, LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply,
    vectorRepresentation_apply, LinearEquiv.coe_toLinearMap,
    ← vectorFrame_eq_toSpecialOrthogonal_vectorFrame_smul s p₀ g v]

open VectorModel in
/-- *The inverse in a frame*: $`[p, v] \mapsto \kappa_p^{-1} v` for every point {lean}`p` of the
principal bundle over {lean}`x`. -/
@[simp]
theorem vectorEquiv_symm_mk (s : SpinCStructure F E 4) {x : X} (p : s.P x)
    (v : VectorModel hQ b) :
    (s.vectorEquiv hQ b x).symm (AssociatedBundle.mk SpinC p v) =
      (s.vectorFrame b p).symm (toVector v) := by
  rw [LinearIsometryEquiv.symm_apply_eq, vectorEquiv_apply s p,
    LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.symm_apply_apply]

end TauCeti.SpinCStructure

namespace TauCeti.OrthonormalFrameLift.Equiv

variable {X : Type*} [TopologicalSpace X] {F : Type*} {E : X → Type w}
  [TopologicalSpace (TotalSpace F E)]
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [Fact (finrank ℝ V = 4)] {Q : QuadraticForm ℝ V}
  {hQ : ∀ v, Q v = -‖v‖ ^ 2} {b : OrthonormalBasis (Fin 4) ℝ V}
  {s t : SpinCStructure F E 4}

/-- *Equivalences of $`\mathrm{Spin}^c` structures preserve the identification of vectors*: the
isomorphism $`[p, v] \mapsto [\varphi p, v]` of the vector bundles induced by an equivalence
$`\varphi : s \simeq t` ({name}`TauCeti.PrincipalBundle.Equiv.associatedContinuousLinearEquiv`)
sends the class of $`v \in E x` for {lean}`s` ({name}`TauCeti.SpinCStructure.vectorEquiv`) to its
class for {lean}`t`. -/
@[simp]
theorem associatedContinuousLinearEquiv_vectorEquiv (φ : s.Equiv t) (x : X) (v : E x) :
    φ.associatedContinuousLinearEquiv ℝ (SpinCStructure.VectorModel hQ b) x
        (s.vectorEquiv hQ b x v) =
      t.vectorEquiv hQ b x v := by
  obtain ⟨p⟩ := s.nonempty_P x
  rw [SpinCStructure.vectorEquiv_apply s p,
    PrincipalBundle.Equiv.associatedContinuousLinearEquiv_mk,
    SpinCStructure.vectorEquiv_apply t (φ.toEquiv x p), vectorFrame_toEquiv]

end TauCeti.OrthonormalFrameLift.Equiv
