/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.Orientation.ThomClass
public import TauCeti.Topology.VectorBundle.Orientation.PositiveSection
import scripts.DocRoles

set_option doc.verso true

/-!
# The Euler class of an oriented vector bundle

Let $`E \to B` be a real vector bundle with model fibre $`F` of dimension $`n + 1`, and let $`o` be
an orientation of $`E`. The _Euler class_ $`e(E, o) \in H^{n+1}(B; \mathbb{Z})`
({forward}`TauCeti.VectorBundleOrientation.eulerClass`) is the pull-back along the zero section of
the image in $`H^{n+1}(E; \mathbb{Z})` of the Thom class $`U \in H^{n+1}(E, E_0; \mathbb{Z})` of the
oriented bundle ({name}`TauCeti.VectorBundleOrientation.thomClass`): it is the value at $`U` of the
Euler class map {name}`TauCeti.eulerClass`, $`H^{n+1}(E, E_0) \to H^{n+1}(B)`
({forward}`TauCeti.VectorBundleOrientation.eulerClass_def`).

Its basic laws follow from those of the Thom class.

* It is natural under pullback of bundles: the Euler class of $`f\cdot E`, with the pulled-back
  orientation, is the pull-back along $`f` of the Euler class of $`E`
  ({forward}`TauCeti.VectorBundleOrientation.eulerClass_pullback`).
* Reversing the orientation negates it ({forward}`TauCeti.VectorBundleOrientation.eulerClass_neg`).
* In odd rank it is $`2`-torsion ({forward}`TauCeti.VectorBundleOrientation.two_smul_eulerClass`).
  The fibrewise antipodal map $`v \mapsto -v` fixes the zero section, so it does not change Euler
  classes, and in odd rank it reverses the orientation of every fibre, so it carries the Thom class
  to the Thom class of the opposite orientation. Hence $`e(E, o) = e(E, -o) = -e(E, o)`. The class
  need not vanish integrally.
* It is the image in $`H^{n+1}(B; \mathbb{Z})` of the pull-back
  $`s^* U \in H^{n+1}(B, B \setminus Z; \mathbb{Z})` of the Thom class along a continuous section
  $`s` nonzero off $`Z`
  ({forward}`TauCeti.VectorBundleOrientation.eulerClass_eq_singularCohomologyπ_thomPairMapOfNeZero`).
* It vanishes when the bundle has a nowhere-zero continuous section
  ({forward}`TauCeti.VectorBundleOrientation.eulerClass_eq_zero_of_forall_ne_zero`).
* In rank one it vanishes over a normal paracompact base
  ({forward}`TauCeti.VectorBundleOrientation.eulerClass_eq_zero_of_finrank_eq_one`): an oriented
  line bundle has a positive, hence nowhere-zero, continuous section
  ({name}`TauCeti.VectorBundleOrientation.exists_continuous_section_ne_zero`). Since one is odd,
  this strengthens $`2 \cdot e(E, o) = 0` to $`e(E, o) = 0`.

Integral coefficients are {lean}`ULift ℤ`, as for the Thom class.

## References

* J. W. Milnor, J. D. Stasheff, _Characteristic Classes_, Annals of Mathematics Studies 76,
  Princeton (1974), §9, Property 9.1 (naturality), Property 9.4 (orientation reversal),
  Property 9.5 ($`2e = 0` in odd rank) and Property 9.7 (a nowhere-zero section kills $`e`).
-/

public section

noncomputable section

open Bundle CategoryTheory Module

universe w

namespace TauCeti.VectorBundleOrientation

variable {B : Type w} [TopologicalSpace B] {F : Type w} [NormedAddCommGroup F]
  [NormedSpace ℝ F] {E : B → Type w} [TopologicalSpace (TotalSpace F E)] [∀ b, AddCommMonoid (E b)]
  [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)] [FiberBundle F E] [VectorBundle ℝ F E]
  {n : ℕ} (o : VectorBundleOrientation F E (Fin (n + 1))) (hF : finrank ℝ F = n + 1)

/-- *The Euler class of an oriented vector bundle.* For an orientation {lean}`o` of a real vector
bundle $`E \to B` with model fibre {lean}`F` of dimension $`n + 1`, this is the class
$`e(E, o) \in H^{n+1}(B; \mathbb{Z})` obtained from the Thom class
$`U \in H^{n+1}(E, E_0; \mathbb{Z})` by restriction to $`H^{n+1}(E; \mathbb{Z})` followed by
pull-back along the zero section. -/
def eulerClass :
    (TopCat.of B).singularCohomology (ModuleCat.of ℤ (ULift.{w} ℤ)) ℤ
      (ModuleCat.of ℤ (ULift.{w} ℤ)) (n + 1) :=
  TauCeti.eulerClass (ModuleCat.of ℤ (ULift.{w} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{w} ℤ)) F E (n + 1)
    (o.thomClass hF)

/-- The Euler class of an oriented bundle is the value of the Euler class map
{name}`TauCeti.eulerClass`, $`H^{n+1}(E, E_0) \to H^{n+1}(B)`, at its Thom class. -/
theorem eulerClass_def :
    o.eulerClass hF = TauCeti.eulerClass (ModuleCat.of ℤ (ULift.{w} ℤ)) ℤ
      (ModuleCat.of ℤ (ULift.{w} ℤ)) F E (n + 1) (o.thomClass hF) :=
  (rfl)

/-- *Reversing the orientation negates the Euler class.* -/
@[simp]
theorem eulerClass_neg : (-o).eulerClass hF = -o.eulerClass hF := by
  rw [eulerClass_def, eulerClass_def, thomClass_neg, map_neg]

/-- *Naturality of the Euler class.* The Euler class of the pullback $`f\cdot E` of an oriented
bundle along a continuous map $`f : B' \to B`, with the pulled-back orientation, is the pull-back
along {lean}`f` of the Euler class of {lean}`E`. -/
theorem eulerClass_pullback {B' : Type w} [TopologicalSpace B'] (f : C(B', B)) :
    (o.pullback f).eulerClass hF =
      TopCat.singularCohomologyMap (TopCat.ofHom f) (n + 1) (o.eulerClass hF) := by
  rw [eulerClass_def, eulerClass_def, ← singularCohomologyMap_pullbackThomPairMap_thomClass]
  -- Term-mode step: the zero of the fibres of `f*E` enters the two sides through instances that
  -- agree only up to unfolding, so `rw [← ConcreteCategory.comp_apply]` cannot match.
  exact ConcreteCategory.congr_hom (TauCeti.eulerClass_pullback F E f (n + 1)) (o.thomClass hF)

/-- In odd rank $`n + 1`, the opposite orientation has the same Euler class: the antipodal map
$`v \mapsto -v` fixes the zero section and carries the Thom class to that of the opposite
orientation. -/
theorem eulerClass_neg_eq_of_even (hn : Even n) : (-o).eulerClass hF = o.eulerClass hF := by
  rw [eulerClass_def, eulerClass_def, ← singularCohomologyMap_negThomPairMap_thomClass o hF hn,
    ← ConcreteCategory.comp_apply, singularCohomologyMap_negThomPairMap_comp_eulerClass]

/-- *In odd rank the Euler class is $`2`-torsion*: for an oriented bundle of rank $`n + 1` with
{lean}`n` even, $`2 \cdot e(E, o) = 0`. -/
theorem two_smul_eulerClass (hn : Even n) : 2 • o.eulerClass hF = 0 := by
  have h := o.eulerClass_neg_eq_of_even hF hn
  rw [eulerClass_neg, neg_eq_iff_add_eq_zero] at h
  rw [two_smul, h]

/-- *The Euler class through a section.* If an oriented real vector bundle has a continuous section
{lean}`s` which is nonzero off a set $`Z \subseteq B`, its Euler class is the image in
$`H^{n+1}(B; \mathbb{Z})` of the relative class $`s^* U \in H^{n+1}(B, B \setminus Z; \mathbb{Z})`,
the pull-back of the Thom class along $`s : (B, B \setminus Z) \longrightarrow (E, E_0)`. -/
theorem eulerClass_eq_singularCohomologyπ_thomPairMapOfNeZero {s : ∀ b, E b}
    (hs : Continuous fun b ↦ TotalSpace.mk' F b (s b)) {Z : Set B} (hs₀ : ∀ b ∉ Z, s b ≠ 0) :
    o.eulerClass hF = (TopPair.ofSubset (X := TopCat.of B) Zᶜ).singularCohomologyπ _ ℤ _ (n + 1)
      (TopPair.singularCohomologyMap (thomPairMapOfNeZero ⟨_, hs⟩ hs₀) (n + 1)
        (o.thomClass hF)) :=
  (eulerClass_def o hF).trans <| (ConcreteCategory.congr_hom
    (TauCeti.eulerClass_eq_singularCohomologyMap_thomPairMapOfNeZero F E hs hs₀ (n + 1))
    (o.thomClass hF)).trans (CategoryTheory.comp_apply _ _ _)

/-- *A nowhere-vanishing section kills the Euler class.* If an oriented real vector bundle has a
continuous section {lean}`s` with $`s b \ne 0` for every $`b`, its Euler class vanishes. -/
theorem eulerClass_eq_zero_of_forall_ne_zero {s : ∀ b, E b}
    (hs : Continuous fun b ↦ TotalSpace.mk' F b (s b)) (hs₀ : ∀ b, s b ≠ 0) :
    o.eulerClass hF = 0 := by
  rw [eulerClass_def, TauCeti.eulerClass_eq_zero_of_forall_ne_zero F E hs hs₀]
  simp

section LineBundle

variable {B : Type w} [TopologicalSpace B] {F : Type w} [NormedAddCommGroup F]
  [NormedSpace ℝ F] {E : B → Type w} [TopologicalSpace (TotalSpace F E)] [∀ b, AddCommGroup (E b)]
  [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)] [FiberBundle F E] [VectorBundle ℝ F E]

/-- *The Euler class of an oriented line bundle vanishes.* For an oriented real vector bundle of
rank one over a normal paracompact base, $`e(E, o) = 0` in $`H^1(B; \mathbb{Z})`: the bundle has a
positive, hence nowhere-zero, continuous section. -/
theorem eulerClass_eq_zero_of_finrank_eq_one [NormalSpace B] [ParacompactSpace B]
    (o : VectorBundleOrientation F E (Fin 1)) (hF : finrank ℝ F = 1) : o.eulerClass hF = 0 := by
  obtain ⟨s, hs, hs₀⟩ := o.exists_continuous_section_ne_zero (by rw [hF, Fintype.card_fin])
  exact o.eulerClass_eq_zero_of_forall_ne_zero hF hs hs₀

end LineBundle

end TauCeti.VectorBundleOrientation
