/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.OrthonormalFrame.Extension.Pullback
public import TauCeti.Topology.VectorBundle.SpinStructure.Spinor
import scripts.DocRoles

set_option doc.verso true

/-!
# The $`\mathrm{Spin}^c` structure of a Spin structure

A Spin structure $`s` of rank $`n \ge 1` on a real vector bundle $`E` with fibre inner products,
with principal $`\mathrm{Spin}(n)`-bundle $`P`, induces a $`\mathrm{Spin}^c` structure
{forward}`TauCeti.SpinStructure.toSpinC` of $`s` ({forward}`TauCeti.SpinStructure.toSpinC`): its
principal bundle is the extension of structure group
$`P \times_{\mathrm{Spin}(n)} \mathrm{Spin}^c(n)` along $`s \mapsto [s, 1]`
({name}`CliffordAlgebra.spinCGroup.ofSpin`), and the frame of $`[p, 1]` is the frame of $`p`
({forward}`TauCeti.SpinStructure.toFrame_inlSpinC`).

The determinant character $`[s, z] \mapsto z^2` is trivial on $`\mathrm{Spin}(n)`, so the class
$`[[p, 1], 1]` in the determinant line of $`\operatorname{toSpinC}(s)` does not depend on the point
$`p` of $`P` over $`x` ({forward}`TauCeti.SpinStructure.determinantLineSection_eq`). It is therefore
a nowhere vanishing section of the determinant line
({forward}`TauCeti.SpinStructure.determinantLineSection_ne_zero`), and it is continuous
({forward}`TauCeti.SpinStructure.continuous_determinantLineSection`). Scaling it identifies every
fibre with $`\mathbb{C}` ({forward}`TauCeti.SpinStructure.determinantLineEquiv`).

The construction is natural: an equivalence of Spin structures induces an equivalence of their
$`\mathrm{Spin}^c` structures ({forward}`TauCeti.OrthonormalFrameLift.Equiv.toSpinC`), and for a
continuous map $`g : Y \to X` the $`\mathrm{Spin}^c` structure of the pullback $`g^* s` is
equivalent to the pullback of $`\operatorname{toSpinC}(s)`
({forward}`TauCeti.SpinStructure.toSpinCPullbackEquiv`).

## Main definitions

* {forward}`TauCeti.SpinStructure.toSpinC`: the $`\mathrm{Spin}^c` structure induced by a Spin
  structure.
* {forward}`TauCeti.SpinStructure.determinantLineSection`: the section $`x \mapsto [[p, 1], 1]` of
  its determinant line.
* {forward}`TauCeti.SpinStructure.determinantLineEquiv`: the identification
  $`\mathbb{C} \simeq L_x`, $`c \mapsto c \cdot \operatorname{determinantLineSection}(x)`.
* {forward}`TauCeti.OrthonormalFrameLift.Equiv.toSpinC`: the equivalence
  $`\operatorname{toSpinC}(s) \simeq \operatorname{toSpinC}(t)` induced by an equivalence
  $`s \simeq t` of Spin structures.
* {forward}`TauCeti.SpinStructure.toSpinCPullbackEquiv`:
  $`\operatorname{toSpinC}(g^* s) \simeq g^* \operatorname{toSpinC}(s)`.

## References

* H. B. Lawson, M.-L. Michelsohn, _Spin Geometry_, Princeton University Press, 1989, Appendix D.
* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, §3.1.
-/

public section

open Bundle MulOpposite CliffordAlgebra

namespace TauCeti

variable {X : Type*} [TopologicalSpace X] {F : Type*} {E : X → Type}
  [TopologicalSpace (TotalSpace F E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiberBundle F E]
  [VectorBundle ℝ F E] {n : ℕ} [NeZero n]

/-- The proof that the standard form on `ℝⁿ`, `n ≥ 1`, is nonzero, on which `Spinᶜ(n)` depends. -/
local notation "hQn" => QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm n 0)

namespace SpinStructure

/-- The inclusion $`\mathrm{Spin}(n) \to \mathrm{Spin}^c(n)` lifts the vector action
$`\mathrm{Spin}(n) \to \mathrm{SO}(n)` along the rotation homomorphism
$`\mathrm{Spin}^c(n) \to \mathrm{SO}(n)`. -/
private theorem comp_ofSpin :
    ((QuadraticMap.specialOrthogonalGroup (realCliffordForm n 0)).subtype.comp
        (spinCGroup.toSpecialOrthogonal (realCliffordForm n 0) hQn)).comp
        (spinCGroup.ofSpin (realCliffordForm n 0) hQn) =
      (QuadraticMap.specialOrthogonalGroup (realCliffordForm n 0)).subtype.comp
        (spinToSpecialOrthogonal (realCliffordForm n 0)) := by
  ext g : 1
  simp [spinCGroup.toSpecialOrthogonal_ofSpin]

variable (s : SpinStructure F E n)

/-- *The $`\mathrm{Spin}^c` structure of a Spin structure*: the extension of its principal
$`\mathrm{Spin}(n)`-bundle $`P` along the inclusion $`\mathrm{Spin}(n) \to \mathrm{Spin}^c(n)`,
$`s \mapsto [s, 1]`. Its principal bundle is $`P \times_{\mathrm{Spin}(n)} \mathrm{Spin}^c(n)`, and
the frame of $`[p, 1]` is the frame of $`p` ({forward}`TauCeti.SpinStructure.toFrame_inlSpinC`). -/
noncomputable def toSpinC : SpinCStructure F E n :=
  s.extendSpinC (spinCGroup.ofSpin _ hQn) (spinCGroup.continuous_ofSpin _ hQn) comp_ofSpin

/-- The point $`[p, 1]` of the principal bundle of {lean}`s.toSpinC` over the point {lean}`p` of
{lean}`s`. -/
noncomputable def inlSpinC {x : X} (p : s.P x) : s.toSpinC.P x :=
  PrincipalBundle.Extend.inl (spinCGroup.ofSpin _ hQn) (spinCGroup.continuous_ofSpin _ hQn) p

/-- The map $`p \mapsto [p, 1]` from the total space of $`P` to that of the principal bundle of
{lean}`s.toSpinC` is continuous. -/
theorem continuous_inlSpinC :
    Continuous fun p : TotalSpace (realCliffordSpinGroupZero n) s.P ↦
      TotalSpace.mk' (spinCGroup (realCliffordForm n 0) hQn) p.proj (s.inlSpinC p.snd) :=
  PrincipalBundle.Extend.continuous_inl s.P _ (spinCGroup.continuous_ofSpin _ hQn)

/-- *Compatibility with frames*: the frame of $`[p, 1]` in the induced $`\mathrm{Spin}^c` structure
is the frame of {lean}`p`. -/
@[simp]
theorem toFrame_inlSpinC (x : X) (p : s.P x) :
    s.toSpinC.toFrame ⟨x, s.inlSpinC p⟩ = s.toFrame ⟨x, p⟩ :=
  OrthonormalFrameLift.toFrame_extendSpinC_inl s (spinCGroup.ofSpin _ hQn)
    (spinCGroup.continuous_ofSpin _ hQn) comp_ofSpin x p

/-- $`[p \cdot g, 1] = [p, 1] \cdot [g, 1]` for $`g \in \mathrm{Spin}(n)`. -/
@[simp]
theorem inlSpinC_smul {x : X} (p : s.P x) (g : realCliffordSpinGroupZero n) :
    s.inlSpinC (op g • p) = op (spinCGroup.ofSpin _ hQn g) • s.inlSpinC p :=
  PrincipalBundle.Extend.inl_smul _ (spinCGroup.continuous_ofSpin _ hQn) p g

/-- The principal $`\mathrm{Spin}^c(n)`-division of $`[p, 1]` and $`[q, 1]` is the image of the
principal $`\mathrm{Spin}(n)`-division of {lean}`p` and {lean}`q`. -/
@[simp]
theorem division_inlSpinC {x : X} (p q : s.P x) :
    PrincipalBundle.division (spinCGroup (realCliffordForm n 0) hQn) (s.inlSpinC p)
        (s.inlSpinC q) =
      spinCGroup.ofSpin _ hQn (PrincipalBundle.division (realCliffordSpinGroupZero n) p q) :=
  PrincipalBundle.Extend.division_inl _ (spinCGroup.continuous_ofSpin _ hQn) p q

/-- The class $`[[p, 1], 1]` in the determinant line of {lean}`s.toSpinC`. -/
noncomputable def determinantLineSection (x : X) : s.toSpinC.determinantLine x :=
  AssociatedBundle.mk _ (s.inlSpinC (Classical.arbitrary (s.P x)))
    (SpinCStructure.DeterminantModel.toComplex.symm 1)

/-- *The section of the determinant line does not depend on the point of $`P`*: for every point
{lean}`p` of $`P` over {lean}`x`, it is $`[[p, 1], 1]`, since $`\mathrm{Spin}(n)` acts trivially on
the determinant model. -/
theorem determinantLineSection_eq {x : X} (p : s.P x) :
    s.determinantLineSection x =
      AssociatedBundle.mk _ (s.inlSpinC p) (SpinCStructure.DeterminantModel.toComplex.symm 1) := by
  rw [determinantLineSection,
    ← PrincipalBundle.smul_division (G := realCliffordSpinGroupZero n) p
      (Classical.arbitrary (s.P x)),
    inlSpinC_smul, AssociatedBundle.mk_smul]
  congr 1
  apply SpinCStructure.DeterminantModel.toComplex.injective
  rw [SpinCStructure.DeterminantModel.toComplex_smul, spinCGroup.det_ofSpin, Circle.coe_one,
    one_mul]

/-- The section of the determinant line vanishes nowhere. -/
theorem determinantLineSection_ne_zero (x : X) : s.determinantLineSection x ≠ 0 := by
  rw [determinantLineSection, ← AssociatedBundle.mk_zero (s.inlSpinC _), Ne,
    (AssociatedBundle.mk_bijective _).injective.eq_iff]
  exact SpinCStructure.DeterminantModel.toComplex.symm.map_ne_zero_iff.mpr one_ne_zero

/-- The identification of the fibre of the determinant line of {lean}`s.toSpinC` at {lean}`x` with
$`\mathbb{C}` given by the canonical section: {lean}`fun c : ℂ => c • s.determinantLineSection x`
({forward}`TauCeti.SpinStructure.determinantLineEquiv_apply`). -/
noncomputable def determinantLineEquiv (x : X) : ℂ ≃ₗ[ℂ] s.toSpinC.determinantLine x :=
  LinearEquiv.trans
    (LinearIsometryEquiv.toLinearEquiv (SpinCStructure.DeterminantModel.toComplex (n := n)).symm)
    (ContinuousLinearEquiv.toLinearEquiv
      (AssociatedBundle.mkContinuousLinearEquiv ℂ _ (s.inlSpinC (Classical.arbitrary (s.P x)))))

@[simp]
theorem determinantLineEquiv_apply (x : X) (c : ℂ) :
    s.determinantLineEquiv x c = c • s.determinantLineSection x := by
  rw [determinantLineSection, ← AssociatedBundle.mk_smul_scalar, ← map_smul, smul_eq_mul, mul_one]
  simp only [determinantLineEquiv, LinearEquiv.trans_apply,
    LinearIsometryEquiv.coe_toLinearEquiv, ContinuousLinearEquiv.coe_toLinearEquiv,
    AssociatedBundle.mkContinuousLinearEquiv_apply]

/-- *The section of the determinant line is continuous.* -/
theorem continuous_determinantLineSection :
    Continuous fun x ↦ TotalSpace.mk' (SpinCStructure.DeterminantModel n) x
      (s.determinantLineSection x) := by
  -- Pulled back to the total space of `P`, the section is `p ↦ [[p, 1], 1]`.
  refine (FiberBundle.isQuotientMap_proj (F := realCliffordSpinGroupZero n)
    (E := s.P)).continuous_iff.2 ?_
  exact (s.continuous_inlSpinC.totalSpaceMk_associatedBundleMk continuous_const).congr
    fun ⟨x, p⟩ ↦ by rw [Function.comp_apply, determinantLineSection_eq s p]

end SpinStructure

/-! ### Naturality -/

namespace OrthonormalFrameLift

open SpinStructure

/-- *Equivalences of Spin structures induce equivalences of their $`\mathrm{Spin}^c` structures*:
$`[p, h] \mapsto [\varphi p, h]` ({name}`TauCeti.OrthonormalFrameLift.Equiv.extend`). -/
noncomputable def Equiv.toSpinC {s t : SpinStructure F E n} (φ : s.Equiv t) :
    s.toSpinC.Equiv t.toSpinC :=
  φ.extend _ (spinCGroup.continuous_ofSpin _ hQn) comp_ofSpin
    spinCGroup.norm_toLp_toSpecialOrthogonal_apply spinCGroup.continuous_toSpecialOrthogonal_apply

@[simp]
theorem Equiv.toSpinC_toEquiv_inlSpinC {s t : SpinStructure F E n} (φ : s.Equiv t) (x : X)
    (p : s.P x) : φ.toSpinC.toEquiv x (s.inlSpinC p) = t.inlSpinC (φ.toEquiv x p) :=
  φ.extend_toEquiv_inl _ _ _ _ _ x p

@[simp]
theorem Equiv.toSpinC_refl (s : SpinStructure F E n) :
    (Equiv.refl s).toSpinC = Equiv.refl s.toSpinC :=
  Equiv.extend_refl _ _ _ _ _ s

@[simp]
theorem Equiv.toSpinC_symm {s t : SpinStructure F E n} (φ : s.Equiv t) :
    φ.symm.toSpinC = φ.toSpinC.symm :=
  φ.extend_symm _ _ _ _ _

@[simp]
theorem Equiv.toSpinC_trans {s t u : SpinStructure F E n} (φ : s.Equiv t) (ψ : t.Equiv u) :
    (φ.trans ψ).toSpinC = φ.toSpinC.trans ψ.toSpinC :=
  φ.extend_trans _ _ _ _ _ ψ

end OrthonormalFrameLift

namespace SpinStructure

variable (s : SpinStructure F E n)

section Pullback

variable {Y : Type*} [TopologicalSpace Y] {K : Type*} [FunLike K Y X] [ContinuousMapClass K Y X]

/-- *The $`\mathrm{Spin}^c` structure of a Spin structure commutes with pullback*: for a continuous
map $`g : Y \to X`, $`\operatorname{toSpinC}(g^* s) \simeq g^* \operatorname{toSpinC}(s)`. Over
$`y`, both principal bundles are $`P_{g(y)} \times_{\mathrm{Spin}(n)} \mathrm{Spin}^c(n)`, and the
equivalence is $`[p, h] \mapsto [p, h]` ({name}`TauCeti.OrthonormalFrameLift.extendPullbackEquiv`).
-/
noncomputable def toSpinCPullbackEquiv (g : K) :
    (toSpinC (s.pullback g)).Equiv (s.toSpinC.pullback g) :=
  s.extendPullbackEquiv _ (spinCGroup.continuous_ofSpin _ hQn) comp_ofSpin
    spinCGroup.norm_toLp_toSpecialOrthogonal_apply spinCGroup.continuous_toSpecialOrthogonal_apply g

/-- The equivalence $`\operatorname{toSpinC}(g^* s) \simeq g^* \operatorname{toSpinC}(s)` sends
$`[p, 1]` to $`[p, 1]`. -/
theorem toSpinCPullbackEquiv_toEquiv_inlSpinC (g : K) (y : Y) (p : s.P (g y)) :
    (s.toSpinCPullbackEquiv g).toEquiv y (inlSpinC (s.pullback g) p) = s.inlSpinC p :=
  s.extendPullbackEquiv_toEquiv_inl _ _ _ _ _ g y p

end Pullback

end SpinStructure

end TauCeti
