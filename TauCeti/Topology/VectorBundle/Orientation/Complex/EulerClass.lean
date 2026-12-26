/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.Orientation.Complex.Basic
public import TauCeti.Topology.VectorBundle.Orientation.EulerClass
import scripts.DocRoles

set_option doc.verso true

/-!
# The Euler class of the underlying real bundle of a complex vector bundle

Let $`E \to B` be a complex vector bundle whose model fibre $`F` has complex dimension $`r + 1`. Its
underlying real bundle $`E_{\mathbb{R}}` has rank $`2r + 2` and carries the canonical orientation
{name}`TauCeti.VectorBundleOrientation.complex` applied to $`F` and $`E`, in which every fibre is
oriented by $`(v_1, i v_1, \ldots, v_{r+1}, i v_{r+1})` for any complex basis
$`(v_1, \ldots, v_{r+1})`. The Euler class of this oriented real bundle is the class
$`e(E_{\mathbb{R}}) \in H^{2r+2}(B; \mathbb{Z})` ({forward}`TauCeti.complexEulerClass`). The
canonical orientation is indexed by
$`\operatorname{Fin}(2 \cdot \operatorname{finrank}_{\mathbb{C}} F)`, while the Euler class of an
oriented bundle is defined for orientations indexed by {forward_lean}`Fin (n + 1)`, so the
definition reindexes along $`2(r + 1) = (2r + 1) + 1`
({name}`TauCeti.VectorBundleOrientation.reindex`).

This is the class that the top Chern class $`c_{r+1}(E)` is to be compared with
($`c_r = e(E_{\mathbb{R}})` in rank $`r`); for a complex line bundle it is the class
$`e(L_{\mathbb{R}}) \in H^{2}(B; \mathbb{Z})` that $`c_1(L)` is compared with. Since the canonical
orientation is natural and constant on trivial bundles, the class inherits the laws of the Euler
class of an oriented bundle:

* it is natural under pullback ({forward}`TauCeti.complexEulerClass_pullback`);
* it vanishes when the bundle has a nowhere-zero continuous section
  ({forward}`TauCeti.complexEulerClass_eq_zero_of_forall_ne_zero`), in particular for the trivial
  bundle $`B \times F` ({forward}`TauCeti.complexEulerClass_trivial`);
* more generally, for a continuous section nonzero off a set $`S`, it is the image of a class of
  $`H^{2r+2}(B, B \setminus S; \mathbb{Z})`
  ({forward}`TauCeti.complexEulerClass_mem_range_singularCohomologyπ`), the pull-back of the Thom
  class along the section.

Integral coefficients are {lean}`ULift ℤ`, as for the Euler class of an oriented bundle.

## Main definitions

* {forward}`TauCeti.complexEulerClass`: the Euler class of the underlying real bundle of a complex
  vector bundle, with its canonical orientation.

## References

* J. W. Milnor, J. D. Stasheff, _Characteristic Classes_, Annals of Mathematics Studies 76,
  Princeton (1974), §14 (the canonical orientation of a complex vector bundle and the top Chern
  class as its Euler class).
-/

public section

noncomputable section

open Bundle Module

universe w

namespace TauCeti

variable {B : Type w} [TopologicalSpace B]
  (F : Type w) [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
  [FiniteDimensional ℂ F]
  (E : B → Type w) [TopologicalSpace (TotalSpace F E)] [∀ b, AddCommGroup (E b)]
  [∀ b, Module ℝ (E b)] [∀ b, Module ℂ (E b)] [∀ b, IsScalarTower ℝ ℂ (E b)]
  [∀ b, TopologicalSpace (E b)] [FiberBundle F E] [VectorBundle ℂ F E]
  {r : ℕ} (hF : finrank ℂ F = r + 1)

local instance instVectorBundleRealComplexEulerClass : VectorBundle ℝ F E :=
  VectorBundle.restrictScalars ℝ ℂ F E

/-- *The Euler class of a complex vector bundle* $`E \to B` of complex rank $`r + 1`: the Euler
class $`e(E_{\mathbb{R}}) \in H^{2r+2}(B; \mathbb{Z})` of the underlying real bundle with its
canonical orientation {lean}`VectorBundleOrientation.complex F E`, reindexed by
{lean}`Fin (2 * finrank ℂ F) ≃ Fin (2 * r + 2)`. -/
def complexEulerClass :
    (TopCat.of B).singularCohomology (ModuleCat.of ℤ (ULift.{w} ℤ)) ℤ
      (ModuleCat.of ℤ (ULift.{w} ℤ)) (2 * r + 2) :=
  (VectorBundleOrientation.reindex (finCongr (by omega))
    (VectorBundleOrientation.complex F E)).eulerClass
    (by rw [finrank_real_eq_two_mul_finrank_complex, hF]; ring)

/-- The Euler class of a complex vector bundle is the Euler class of its canonical orientation,
reindexed along {lean}`Fin (2 * finrank ℂ F) ≃ Fin (2 * r + 2)`. -/
theorem complexEulerClass_def :
    complexEulerClass F E hF =
      (VectorBundleOrientation.reindex (finCongr (by omega))
        (VectorBundleOrientation.complex F E)).eulerClass
        (by rw [finrank_real_eq_two_mul_finrank_complex, hF]; ring) :=
  (rfl)

/-- *Naturality of the Euler class of a complex vector bundle.* The Euler class of the pullback
$`f\cdot E` along a continuous map $`f : B' \to B` is the pull-back along {lean}`f` of the Euler
class of {lean}`E`. -/
theorem complexEulerClass_pullback {B' : Type w} [TopologicalSpace B'] (f : C(B', B)) :
    complexEulerClass F ((⇑f) *ᵖ E) hF =
      TopCat.singularCohomologyMap (TopCat.ofHom f) (2 * r + 2) (complexEulerClass F E hF) := by
  rw [complexEulerClass_def, complexEulerClass_def,
    ← VectorBundleOrientation.pullback_complex, ← VectorBundleOrientation.pullback_reindex]
  exact VectorBundleOrientation.eulerClass_pullback _ _ f

/-- *A nowhere-vanishing section kills the Euler class of a complex vector bundle.* If {lean}`E` has
a continuous section {lean}`s` with $`s b \ne 0` for every $`b`, then $`e(E_{\mathbb{R}}) = 0`. -/
theorem complexEulerClass_eq_zero_of_forall_ne_zero {s : ∀ b, E b}
    (hs : Continuous fun b ↦ TotalSpace.mk' F b (s b)) (hs₀ : ∀ b, s b ≠ 0) :
    complexEulerClass F E hF = 0 :=
  VectorBundleOrientation.eulerClass_eq_zero_of_forall_ne_zero _ _ hs hs₀

/-- *The Euler class of a complex vector bundle through a section.* If {lean}`E` has a continuous
section {lean}`s` which is nonzero off a set $`S \subseteq B`, then $`e(E_{\mathbb{R}})` is the
image in $`H^{2r+2}(B; \mathbb{Z})` of a class of $`H^{2r+2}(B, B \setminus S; \mathbb{Z})`, the
pull-back of the Thom class along {lean}`s`. -/
theorem complexEulerClass_mem_range_singularCohomologyπ {s : ∀ b, E b}
    (hs : Continuous fun b ↦ TotalSpace.mk' F b (s b)) {S : Set B} (hS : ∀ b ∉ S, s b ≠ 0) :
    complexEulerClass F E hF ∈ Set.range
      ((TopPair.ofSubset (Sᶜ : Set (TopCat.of B))).singularCohomologyπ
        (ModuleCat.of ℤ (ULift.{w} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{w} ℤ)) (2 * r + 2)) :=
  ⟨_, (VectorBundleOrientation.eulerClass_eq_singularCohomologyπ_thomPairMapOfNeZero _ _ hs
    hS).symm⟩

variable (B) in
/-- *The Euler class of a trivial complex vector bundle vanishes*: the trivial bundle $`B \times F`
of positive complex rank has a nonzero constant section. -/
@[simp]
theorem complexEulerClass_trivial : complexEulerClass F (Bundle.Trivial B F) hF = 0 := by
  have : Nontrivial F := Module.nontrivial_of_finrank_eq_succ hF
  rw [complexEulerClass_def, VectorBundleOrientation.eulerClass_def,
    TauCeti.eulerClass_trivial_eq_zero]
  rfl

end TauCeti
