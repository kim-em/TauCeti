/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.AB
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.LongExactSequence
public import TauCeti.Topology.Sheaves.KSheaf.Cech.Basic
import TauCeti.CategoryTheory.Limits.Preserves.Shapes.Kernels
import TauCeti.Topology.Sheaves.KSheaf.Cech.Stalk
import TauCeti.Topology.Sheaves.KSheaf.Kernel
import scripts.DocRoles

set_option doc.verso true

/-!
# The long exact sequence of compact-cover Čech cohomology for stalkwise exact sequences

Let $`0 \longrightarrow F \longrightarrow G \longrightarrow H \longrightarrow 0` be a sequence of
K-presheaves of modules on a compact Hausdorff space, whose values are colimits over compact
neighbourhoods (the third K-sheaf axiom), and which is short exact on every stalk
$`F(\{x\}) \longrightarrow G(\{x\}) \longrightarrow H(\{x\})` and at the empty set. It need not be
exact on the other compact sets. Pardon's Lemma A.4.20 says that it still induces a long exact
sequence of compact-cover Čech cohomology
$`0 \longrightarrow H^0(F) \longrightarrow H^0(G) \longrightarrow H^0(H) \longrightarrow H^1(F) \longrightarrow \cdots \longrightarrow H^n(F) \longrightarrow H^n(G) \longrightarrow H^n(H) \longrightarrow H^{n+1}(F) \longrightarrow \cdots`.

The sequence
$`0 \longrightarrow \ker g \longrightarrow G \longrightarrow \operatorname{coim}(g) \longrightarrow 0`
of the right map $`g : G \longrightarrow H` is short exact on every compact set, so it has the long
exact sequence of {name}`TauCeti.CategoryTheory.cechCohomologyδ`. The comparison maps
$`F \longrightarrow \ker g` and $`\operatorname{coim}(g) \cong im g \longrightarrow H` are
isomorphisms on stalks and at $`\emptyset`, so they induce isomorphisms on Čech cohomology
({name}`TopCat.KPresheaf.isIso_compactCoverCechCohomology_map_of_forall_isIso_app_singleton` for the
first, and the vanishing of the Čech cohomology of $`\operatorname{coker}(g)` for the second). The
connecting map {forward}`TopCat.KPresheaf.compactCoverCechCohomologyδ` is transported along these
isomorphisms.

The short exactness at $`\emptyset` cannot be dropped: the Čech complexes of a cover by two disjoint
compact sets see the values on their empty intersection.

## Main definitions

* {forward}`TopCat.KPresheaf.compactCoverCechCohomologyδ`: the connecting map
  $`H^n(H) \longrightarrow H^{n+1}(F)`.

## Main results

* {forward}`TopCat.KPresheaf.map_comp_compactCoverCechCohomologyδ_comp_map`: the connecting map is
  that of
  $`0 \longrightarrow \ker g \longrightarrow G \longrightarrow \operatorname{coim}(g) \longrightarrow 0`,
  up to the isomorphisms induced by $`\operatorname{coim}(g) \longrightarrow H` and
  $`F \longrightarrow \ker g`.
* {forward}`TopCat.KPresheaf.compactCoverCechCohomologyδ_naturality`: the connecting map is natural
  in morphisms of stalkwise short exact sequences.
* {forward}`TopCat.KPresheaf.mono_compactCoverCechCohomology_map_zero`: exactness at $`H^0(F)`, that
  is, $`H^0(F) \longrightarrow H^0(G)` is a monomorphism (Pardon, Lemma A.4.20).
* {forward}`TopCat.KPresheaf.compactCoverCechCohomology_exact₁`: exactness at $`H^{n+1}(F)`, after
  the connecting map (Pardon, Lemma A.4.20).
* {forward}`TopCat.KPresheaf.compactCoverCechCohomology_exact₂` and
  {forward}`TopCat.KPresheaf.compactCoverCechCohomology_exact₃`: exactness at $`H^n(G)` and
  $`H^n(H)` (Pardon, Lemma A.4.20).

## References

* J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), arXiv:1309.2370v6, Appendix A.4,
  Lemma A.4.20.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace TauCeti.CategoryTheory TauCeti.Topology

universe u

namespace TopCat.KPresheaf

variable {X : TopCat.{u}} [CompactSpace X] [T2Space X] {R : Type u} [Ring R]
  {S : ShortComplex (KPresheaf (ModuleCat.{u} R) X)}
  (h₁ : ∀ K : Compacts X, Nonempty (IsColimit (S.X₁.coconeOfCompacts K)))
  (h₂ : ∀ K : Compacts X, Nonempty (IsColimit (S.X₂.coconeOfCompacts K)))
  (h₃ : ∀ K : Compacts X, Nonempty (IsColimit (S.X₃.coconeOfCompacts K)))
  (hbot : (S.map ((evaluation _ (ModuleCat.{u} R)).obj (op ⊥))).ShortExact)
  (hstalk : ∀ x : X, (S.map ((evaluation _ (ModuleCat.{u} R)).obj (op {x}))).ShortExact)

/-- The sequence
$`0 \longrightarrow \ker g \longrightarrow G \longrightarrow \operatorname{coim}(g) \longrightarrow 0`
of the right map $`g` of {lean}`S`, which is short exact on every compact set. -/
private abbrev kernelCoimage (S : ShortComplex (KPresheaf (ModuleCat.{u} R) X)) :
    ShortComplex (KPresheaf (ModuleCat.{u} R) X) :=
  ShortComplex.mk (kernel.ι S.g) (Abelian.coimage.π S.g) (by simp)

omit [CompactSpace X] [T2Space X] in
private lemma shortExact_kernelCoimage (S : ShortComplex (KPresheaf (ModuleCat.{u} R) X)) :
    (kernelCoimage S).ShortExact :=
  { exact := ShortComplex.exact_cokernel (kernel.ι S.g) }

include h₁ h₂ h₃ hbot hstalk in
/-- The map from {lean}`S.X₁` to $`\ker g` induces isomorphisms on compact-cover Čech cohomology. -/
private lemma isIso_map_kernelLift (n : ℕ) :
    IsIso ((compactCoverCechCohomology X (ModuleCat.{u} R) n).map
      (kernel.lift S.g S.f S.zero)) :=
  isIso_compactCoverCechCohomology_map_of_forall_isIso_app_singleton _ h₁
    (fun K ↦ nonempty_isColimit_coconeOfCompacts_kernel S.g K (h₂ K) (h₃ K))
    (((evaluation _ _).obj (op ⊥)).isIso_map_kernelLift_of_shortExact hbot)
    (fun x ↦ ((evaluation _ _).obj (op ({x} : Compacts X))).isIso_map_kernelLift_of_shortExact
      (hstalk x)) n

include h₂ h₃ hbot hstalk in
/-- The map from $`\operatorname{coim}(g)` to {lean}`S.X₃` induces isomorphisms on compact-cover
Čech cohomology. -/
private lemma isIso_map_factorThruCoimage (n : ℕ) :
    IsIso ((compactCoverCechCohomology X (ModuleCat.{u} R) n).map
      (Abelian.factorThruCoimage S.g)) := by
  -- `im g ⟶ H` has the cokernel of `g`, which has no Čech cohomology, as cokernel
  have hC (L : Compacts X)
      (hL : (S.map ((evaluation _ (ModuleCat.{u} R)).obj (op L))).ShortExact) :
      IsZero ((cokernel S.g).obj (op L)) :=
    have : Epi (((evaluation _ (ModuleCat.{u} R)).obj (op L)).map S.g) := hL.epi_g
    ((evaluation _ (ModuleCat.{u} R)).obj (op L)).isZero_obj_cokernel_of_epi_map S.g
  have := isIso_cechCohomology_map_image_ι_of_isZero_cokernel _ _ S.g
    (isZero_compactCoverCechCohomology_obj_of_forall_isZero_singleton (hC ⊥ hbot)
      (fun K ↦ nonempty_isColimit_coconeOfCompacts_cokernel S.g K (h₂ K) (h₃ K))
      (fun x ↦ hC _ (hstalk x))) n
  -- `coim g ⟶ H` is `coim g ≅ im g` followed by `im g ⟶ H`
  have hfac : Abelian.factorThruCoimage S.g =
      Abelian.coimageImageComparison S.g ≫ Abelian.image.ι S.g := by
    rw [← cancel_epi (Abelian.coimage.π S.g), Abelian.coimage.fac,
      Abelian.coimage_image_factorisation]
  rw [hfac, Functor.map_comp]
  infer_instance

/-- The connecting map of the long exact sequence of
$`0 \longrightarrow \ker g \longrightarrow G \longrightarrow \operatorname{coim}(g) \longrightarrow 0`.
-/
private abbrev kernelCoimageδ (S : ShortComplex (KPresheaf (ModuleCat.{u} R) X)) (n : ℕ) :
    (compactCoverCechCohomology X (ModuleCat.{u} R) n).obj (Abelian.coimage S.g) ⟶
      (compactCoverCechCohomology X (ModuleCat.{u} R) (n + 1)).obj (kernel S.g) :=
  cechCohomologyδ FiniteCompactCover.toFormalCoproduct (fun _ _ h ↦ h)
    (fun _ ↦ (shortExact_kernelCoimage S).map_of_exact _) n

/-- *The connecting map of a stalkwise short exact sequence of K-presheaves.* For a sequence
$`0 \longrightarrow F \longrightarrow G \longrightarrow H \longrightarrow 0` of K-presheaves of
modules on a compact Hausdorff space satisfying the third K-sheaf axiom, which is short exact on
every stalk and at $`\emptyset`, the connecting map $`H^n(H) \longrightarrow H^{n+1}(F)` on
compact-cover Čech cohomology. It is the connecting map of
$`0 \longrightarrow \ker g \longrightarrow G \longrightarrow \operatorname{coim}(g) \longrightarrow 0`,
composed with the inverses of the isomorphisms induced by
$`\operatorname{coim}(g) \longrightarrow H` and $`F \longrightarrow \ker g`. -/
def compactCoverCechCohomologyδ (n : ℕ) :
    (compactCoverCechCohomology X (ModuleCat.{u} R) n).obj S.X₃ ⟶
      (compactCoverCechCohomology X (ModuleCat.{u} R) (n + 1)).obj S.X₁ :=
  have := isIso_map_factorThruCoimage h₂ h₃ hbot hstalk n
  have := isIso_map_kernelLift h₁ h₂ h₃ hbot hstalk (n + 1)
  inv ((compactCoverCechCohomology X (ModuleCat.{u} R) n).map (Abelian.factorThruCoimage S.g)) ≫
    kernelCoimageδ S n ≫
      inv ((compactCoverCechCohomology X (ModuleCat.{u} R) (n + 1)).map
        (kernel.lift S.g S.f S.zero))

/-- The connecting map, preceded by the map induced by $`\operatorname{coim}(g) \longrightarrow H`,
is the connecting map of
$`0 \longrightarrow \ker g \longrightarrow G \longrightarrow \operatorname{coim}(g) \longrightarrow 0`
followed by the inverse of the map induced by $`F \longrightarrow \ker g`. -/
private lemma map_factorThruCoimage_comp_compactCoverCechCohomologyδ (n : ℕ) :
    have := isIso_map_kernelLift h₁ h₂ h₃ hbot hstalk (n + 1)
    (compactCoverCechCohomology X (ModuleCat.{u} R) n).map (Abelian.factorThruCoimage S.g) ≫
        compactCoverCechCohomologyδ h₁ h₂ h₃ hbot hstalk n =
      kernelCoimageδ S n ≫ inv ((compactCoverCechCohomology X (ModuleCat.{u} R) (n + 1)).map
        (kernel.lift S.g S.f S.zero)) := by
  simp [compactCoverCechCohomologyδ]

/-- $`H^n(g)` factors through $`H^n(\operatorname{coim}(g))`. -/
private lemma map_g_eq (n : ℕ) :
    (compactCoverCechCohomology X (ModuleCat.{u} R) n).map S.g =
      (compactCoverCechCohomology X (ModuleCat.{u} R) n).map (Abelian.coimage.π S.g) ≫
        (compactCoverCechCohomology X (ModuleCat.{u} R) n).map (Abelian.factorThruCoimage S.g) := by
  rw [← Functor.map_comp, Abelian.coimage.fac]

/-- $`H^n(f)` factors through $`H^n(\ker g)`. -/
private lemma map_f_eq (n : ℕ) :
    (compactCoverCechCohomology X (ModuleCat.{u} R) n).map S.f =
      (compactCoverCechCohomology X (ModuleCat.{u} R) n).map (kernel.lift S.g S.f S.zero) ≫
        (compactCoverCechCohomology X (ModuleCat.{u} R) n).map (kernel.ι S.g) := by
  rw [← Functor.map_comp, kernel.lift_ι]

/-- *The connecting map through
$`0 \to \ker g \to G \to \operatorname{coim}(g) \to 0`.*
Composed with the maps induced by $`\operatorname{coim}(g) \longrightarrow H` and
$`F \longrightarrow \ker g`, the connecting map of a stalkwise short exact sequence is the
connecting map of the objectwise short exact sequence
$`0 \longrightarrow \ker g \longrightarrow G \longrightarrow \operatorname{coim}(g) \longrightarrow 0`.
-/
theorem map_comp_compactCoverCechCohomologyδ_comp_map (n : ℕ) :
    (compactCoverCechCohomology X (ModuleCat.{u} R) n).map (Abelian.factorThruCoimage S.g) ≫
      compactCoverCechCohomologyδ h₁ h₂ h₃ hbot hstalk n ≫
        (compactCoverCechCohomology X (ModuleCat.{u} R) (n + 1)).map
          (kernel.lift S.g S.f S.zero) =
      cechCohomologyδ (S := ShortComplex.mk (kernel.ι S.g) (Abelian.coimage.π S.g) (by simp))
        FiniteCompactCover.toFormalCoproduct (fun _ _ h ↦ h)
        (fun _ ↦ ShortComplex.ShortExact.map_of_exact
          { exact := ShortComplex.exact_cokernel (kernel.ι S.g) } _) n := by
  simp [compactCoverCechCohomologyδ]

/-- *Naturality of the connecting map.* A morphism $`\varphi : S \longrightarrow T` of stalkwise
short exact sequences of K-presheaves satisfying the third K-sheaf axiom commutes with the
connecting maps of {lean}`S` and {lean}`T`. -/
@[reassoc]
theorem compactCoverCechCohomologyδ_naturality
    {T : ShortComplex (KPresheaf (ModuleCat.{u} R) X)}
    (h₁' : ∀ K : Compacts X, Nonempty (IsColimit (T.X₁.coconeOfCompacts K)))
    (h₂' : ∀ K : Compacts X, Nonempty (IsColimit (T.X₂.coconeOfCompacts K)))
    (h₃' : ∀ K : Compacts X, Nonempty (IsColimit (T.X₃.coconeOfCompacts K)))
    (hbot' : (T.map ((evaluation _ (ModuleCat.{u} R)).obj (op ⊥))).ShortExact)
    (hstalk' : ∀ x : X, (T.map ((evaluation _ (ModuleCat.{u} R)).obj (op {x}))).ShortExact)
    (φ : S ⟶ T) (n : ℕ) :
    compactCoverCechCohomologyδ h₁ h₂ h₃ hbot hstalk n ≫
        (compactCoverCechCohomology X (ModuleCat.{u} R) (n + 1)).map φ.τ₁ =
      (compactCoverCechCohomology X (ModuleCat.{u} R) n).map φ.τ₃ ≫
        compactCoverCechCohomologyδ h₁' h₂' h₃' hbot' hstalk' n := by
  have := isIso_map_factorThruCoimage h₂ h₃ hbot hstalk n
  have := isIso_map_kernelLift h₁' h₂' h₃' hbot' hstalk' (n + 1)
  -- the morphism induced by `φ` on the sequences `0 ⟶ ker g ⟶ G ⟶ coim g ⟶ 0`
  let ψ₁ := kernel.map S.g T.g φ.τ₂ φ.τ₃ φ.comm₂₃.symm
  let ψ : kernelCoimage S ⟶ kernelCoimage T :=
    { τ₁ := ψ₁
      τ₂ := φ.τ₂
      τ₃ := cokernel.map (kernel.ι S.g) (kernel.ι T.g) ψ₁ φ.τ₂ (by simp [ψ₁])
      comm₁₂ := by simp [ψ₁]
      comm₂₃ := by simp }
  have hker : φ.τ₁ ≫ kernel.lift T.g T.f T.zero = kernel.lift S.g S.f S.zero ≫ ψ.τ₁ := by
    rw [← cancel_mono (kernel.ι T.g)]
    simp [ψ, ψ₁, φ.comm₁₂]
  have hcoim : Abelian.factorThruCoimage S.g ≫ φ.τ₃ = ψ.τ₃ ≫ Abelian.factorThruCoimage T.g := by
    rw [← cancel_epi (Abelian.coimage.π S.g)]
    simp [ψ, φ.comm₂₃]
  rw [← cancel_epi ((compactCoverCechCohomology X (ModuleCat.{u} R) n).map
      (Abelian.factorThruCoimage S.g)), ← cancel_mono
      ((compactCoverCechCohomology X (ModuleCat.{u} R) (n + 1)).map (kernel.lift T.g T.f T.zero)),
    Category.assoc, Category.assoc, ← Functor.map_comp, hker, Functor.map_comp,
    reassoc_of% map_comp_compactCoverCechCohomologyδ_comp_map, ← Functor.map_comp_assoc, hcoim,
    Functor.map_comp_assoc, Category.assoc, Category.assoc,
    map_comp_compactCoverCechCohomologyδ_comp_map]
  exact cechCohomologyδ_naturality (S := kernelCoimage S) _ _ _
    (fun _ ↦ (shortExact_kernelCoimage T).map_of_exact _) ψ n

/-- The right map followed by the connecting map is zero. -/
@[reassoc (attr := simp)]
theorem compactCoverCechCohomology_comp_δ (n : ℕ) :
    (compactCoverCechCohomology X (ModuleCat.{u} R) n).map S.g ≫
      compactCoverCechCohomologyδ h₁ h₂ h₃ hbot hstalk n = 0 := by
  have := isIso_map_kernelLift h₁ h₂ h₃ hbot hstalk (n + 1)
  rw [← cancel_mono ((compactCoverCechCohomology X (ModuleCat.{u} R) (n + 1)).map
    (kernel.lift S.g S.f S.zero)), zero_comp, Category.assoc, map_g_eq, Category.assoc,
    map_comp_compactCoverCechCohomologyδ_comp_map]
  exact cechCohomology_comp_δ (S := kernelCoimage S) _ _ _ n

/-- The connecting map followed by the left map is zero. -/
@[reassoc (attr := simp)]
theorem compactCoverCechCohomologyδ_comp (n : ℕ) :
    compactCoverCechCohomologyδ h₁ h₂ h₃ hbot hstalk n ≫
      (compactCoverCechCohomology X (ModuleCat.{u} R) (n + 1)).map S.f = 0 := by
  have := isIso_map_factorThruCoimage h₂ h₃ hbot hstalk n
  rw [← cancel_epi ((compactCoverCechCohomology X (ModuleCat.{u} R) n).map
      (Abelian.factorThruCoimage S.g)),
    comp_zero, map_f_eq, reassoc_of% map_comp_compactCoverCechCohomologyδ_comp_map]
  exact cechCohomologyδ_comp (S := kernelCoimage S) _ _ _ n

include h₁ h₂ h₃ hbot hstalk in
/-- *Pardon, Lemma A.4.20, exactness at the middle term.* For a sequence
$`0 \longrightarrow F \longrightarrow G \longrightarrow H \longrightarrow 0` of K-presheaves of
modules on a compact Hausdorff space satisfying the third K-sheaf axiom, which is short exact on
every stalk and at $`\emptyset`, the sequence
$`H^n(F) \longrightarrow H^n(G) \longrightarrow H^n(H)` of compact-cover Čech cohomology is exact.
-/
theorem compactCoverCechCohomology_exact₂ (n : ℕ) :
    (S.map (compactCoverCechCohomology X (ModuleCat.{u} R) n)).Exact := by
  have := isIso_map_kernelLift h₁ h₂ h₃ hbot hstalk n
  have := isIso_map_factorThruCoimage h₂ h₃ hbot hstalk n
  -- the sequence is isomorphic to that of `0 ⟶ ker g ⟶ G ⟶ coim g ⟶ 0`
  refine ShortComplex.exact_of_iso ?_ (cechCohomology_exact₂ (S := kernelCoimage S)
    FiniteCompactCover.toFormalCoproduct (fun _ _ h ↦ h)
    (fun _ ↦ (shortExact_kernelCoimage S).map_of_exact _) n)
  exact ShortComplex.isoMk
    (asIso ((compactCoverCechCohomology X (ModuleCat.{u} R) n).map
      (kernel.lift S.g S.f S.zero))).symm (Iso.refl _)
    (asIso ((compactCoverCechCohomology X (ModuleCat.{u} R) n).map
      (Abelian.factorThruCoimage S.g)))
    (by simp [map_f_eq]) (by simp [map_g_eq])

/-- *Pardon, Lemma A.4.20, exactness at the right term.* For a sequence
$`0 \longrightarrow F \longrightarrow G \longrightarrow H \longrightarrow 0` of K-presheaves of
modules on a compact Hausdorff space satisfying the third K-sheaf axiom, which is short exact on
every stalk and at $`\emptyset`, the sequence
$`H^n(G) \longrightarrow H^n(H) \longrightarrow H^{n+1}(F)` of compact-cover Čech cohomology is
exact. -/
theorem compactCoverCechCohomology_exact₃ (n : ℕ) :
    (ShortComplex.mk ((compactCoverCechCohomology X (ModuleCat.{u} R) n).map S.g)
      (compactCoverCechCohomologyδ h₁ h₂ h₃ hbot hstalk n)
      (compactCoverCechCohomology_comp_δ h₁ h₂ h₃ hbot hstalk n)).Exact := by
  have := isIso_map_kernelLift h₁ h₂ h₃ hbot hstalk (n + 1)
  have := isIso_map_factorThruCoimage h₂ h₃ hbot hstalk n
  -- the sequence is isomorphic to that of `0 ⟶ ker g ⟶ G ⟶ coim g ⟶ 0`
  refine ShortComplex.exact_of_iso ?_ (cechCohomology_exact₃ (S := kernelCoimage S)
    FiniteCompactCover.toFormalCoproduct (fun _ _ h ↦ h)
    (fun _ ↦ (shortExact_kernelCoimage S).map_of_exact _) n)
  exact ShortComplex.isoMk (Iso.refl _)
    (asIso ((compactCoverCechCohomology X (ModuleCat.{u} R) n).map
      (Abelian.factorThruCoimage S.g)))
    (asIso ((compactCoverCechCohomology X (ModuleCat.{u} R) (n + 1)).map
      (kernel.lift S.g S.f S.zero))).symm (by simp [map_g_eq])
    (map_factorThruCoimage_comp_compactCoverCechCohomologyδ h₁ h₂ h₃ hbot hstalk n)

/-- *Pardon, Lemma A.4.20, exactness at the left term.* For a sequence
$`0 \longrightarrow F \longrightarrow G \longrightarrow H \longrightarrow 0` of K-presheaves of
modules on a compact Hausdorff space satisfying the third K-sheaf axiom, which is short exact on
every stalk and at $`\emptyset`, the sequence
$`H^n(H) \longrightarrow H^{n+1}(F) \longrightarrow H^{n+1}(G)` of compact-cover Čech cohomology is
exact. -/
theorem compactCoverCechCohomology_exact₁ (n : ℕ) :
    (ShortComplex.mk (compactCoverCechCohomologyδ h₁ h₂ h₃ hbot hstalk n)
      ((compactCoverCechCohomology X (ModuleCat.{u} R) (n + 1)).map S.f)
      (compactCoverCechCohomologyδ_comp h₁ h₂ h₃ hbot hstalk n)).Exact := by
  have := isIso_map_kernelLift h₁ h₂ h₃ hbot hstalk (n + 1)
  have := isIso_map_factorThruCoimage h₂ h₃ hbot hstalk n
  -- the sequence is isomorphic to that of `0 ⟶ ker g ⟶ G ⟶ coim g ⟶ 0`
  refine ShortComplex.exact_of_iso ?_ (cechCohomology_exact₁ (S := kernelCoimage S)
    FiniteCompactCover.toFormalCoproduct (fun _ _ h ↦ h)
    (fun _ ↦ (shortExact_kernelCoimage S).map_of_exact _) n)
  exact ShortComplex.isoMk
    (asIso ((compactCoverCechCohomology X (ModuleCat.{u} R) n).map
      (Abelian.factorThruCoimage S.g)))
    (asIso ((compactCoverCechCohomology X (ModuleCat.{u} R) (n + 1)).map
      (kernel.lift S.g S.f S.zero))).symm (Iso.refl _)
    (map_factorThruCoimage_comp_compactCoverCechCohomologyδ h₁ h₂ h₃ hbot hstalk n)
    (by simp [map_f_eq])

include h₁ h₂ h₃ hbot hstalk in
/-- *Pardon, Lemma A.4.20, the initial term.* For a sequence
$`0 \longrightarrow F \longrightarrow G \longrightarrow H \longrightarrow 0` of K-presheaves of
modules on a compact Hausdorff space satisfying the third K-sheaf axiom, which is short exact on
every stalk and at $`\emptyset`, the map $`H^0(F) \longrightarrow H^0(G)` on compact-cover Čech
cohomology is a monomorphism. -/
theorem mono_compactCoverCechCohomology_map_zero :
    Mono ((compactCoverCechCohomology X (ModuleCat.{u} R) 0).map S.f) := by
  have := isIso_map_kernelLift h₁ h₂ h₃ hbot hstalk 0
  -- `ker g ⟶ G` is monic in degree zero, by the long exact sequence of `0 ⟶ ker g ⟶ G ⟶ coim g ⟶ 0`
  have := mono_cechCohomology_map_zero (S := kernelCoimage S) FiniteCompactCover.toFormalCoproduct
    (fun _ _ h ↦ h) (fun _ ↦ (shortExact_kernelCoimage S).map_of_exact _)
  rw [map_f_eq]
  exact mono_comp _ _

end TopCat.KPresheaf
