/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.Homology
public import TauCeti.Topology.Sheaves.Cech.Flasque
public import TauCeti.Topology.Sheaves.Cech.Sheafification
import scripts.DocRoles

set_option doc.verso true

/-!
# The long exact sequence of Čech cohomology for sheaves on paracompact spaces

Let $`X` be a paracompact normal space (for instance a compact Hausdorff space, or a paracompact
Hausdorff space such as a Hausdorff second-countable manifold) and
$`0 \longrightarrow F_1 \longrightarrow F_2 \longrightarrow F_3 \longrightarrow 0` a short exact
sequence of sheaves of modules on $`X`. The sequence of underlying presheaves need not be exact on
the right, since sections of $`F_3` lift to $`F_2` only locally, so the long exact coefficient
sequence of {name}`TauCeti.CategoryTheory.cechCohomologyδ` does not apply to it directly. It applies
to the presheaf cokernel $`Q` of $`F_1 \longrightarrow F_2`, and the canonical map
$`Q \longrightarrow F_3` becomes an isomorphism after sheafification. As $`Q` vanishes on the empty
open, the map $`Q \longrightarrow F_3` induces isomorphisms on cover-colimit Čech cohomology
({name}`TauCeti.Topology.isIso_cechCohomology_map_of_isIso_sheafification`). Transporting the
presheaf connecting map along these isomorphisms gives the connecting map
{forward}`CategoryTheory.ShortComplex.ShortExact.cechCohomologyδ` and, writing $`H^n(X, F)` for the
cover-colimit Čech cohomology, a long exact sequence
$`\cdots \longrightarrow H^n(X, F_2) \longrightarrow H^n(X, F_3) \longrightarrow H^{n+1}(X, F_1) \longrightarrow H^{n+1}(X, F_2) \longrightarrow \cdots`,
starting with a monomorphism in degree $`0`.

The connecting map is characterized by its compatibility with the connecting maps of short exact
sequences of presheaves mapping to
$`0 \longrightarrow F_1 \longrightarrow F_2 \longrightarrow F_3 \longrightarrow 0`
({forward}`CategoryTheory.ShortComplex.ShortExact.cechCohomologyδ_naturality_of_presheaf`), and is
natural in morphisms of short exact sequences of sheaves.

When $`X` is compact and $`F_2` is flasque, its higher Čech cohomology vanishes
({name}`TauCeti.Topology.isZero_cechCohomology_succ_of_isFlasque`), so the connecting map
$`H^n(X, F_3) \longrightarrow H^{n+1}(X, F_1)` is an isomorphism for $`n \ge 1` and an epimorphism
for $`n = 0`. Applied to the embedding of a sheaf in its flasque Godement sheaf, this is the
dimension shift used to compare Čech cohomology with derived-functor cohomology on compact Hausdorff
spaces.

## Main definitions

* {forward}`CategoryTheory.ShortComplex.ShortExact.cechCohomologyδ`: the connecting map
  $`H^n(X, F_3) \longrightarrow H^{n+1}(X, F_1)`.

## Main results

* {forward}`CategoryTheory.ShortComplex.ShortExact.cechCohomology_exact₁`,
  {forward}`CategoryTheory.ShortComplex.ShortExact.cechCohomology_exact₂` and
  {forward}`CategoryTheory.ShortComplex.ShortExact.cechCohomology_exact₃`: exactness of the long
  exact sequence at every position, and
  {forward}`CategoryTheory.ShortComplex.ShortExact.mono_cechCohomology_map_zero`: its first map is
  monic.
* {forward}`CategoryTheory.ShortComplex.ShortExact.cechCohomologyδ_naturality`: naturality in
  morphisms of short exact sequences of sheaves.
* {forward}`CategoryTheory.ShortComplex.ShortExact.δ_comp_toCechCohomology_app`: on a cover for
  which the sequence of Čech complexes is short exact, the connecting map is that of the Čech
  complexes.
* {forward}`CategoryTheory.ShortComplex.ShortExact.isIso_cechCohomologyδ_succ_of_isFlasque` and
  {forward}`CategoryTheory.ShortComplex.ShortExact.epi_cechCohomologyδ_zero_of_isFlasque`: dimension
  shifting along a short exact sequence with flasque middle term, on compact normal spaces.

## References

* The Stacks Project, Cohomology of Sheaves, Lemma 20.16.2 (tag 09V2), for Čech cohomology of
  sheaves on compact Hausdorff spaces.
* R. Godement, _Topologie algébrique et théorie des faisceaux_, Hermann, 1958, Chapter II, §5.10,
  for Čech cohomology of sheaves on paracompact spaces.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace TauCeti.Topology

universe u

namespace CategoryTheory.ShortComplex.ShortExact

variable {X : TopCat.{u}} {R : Type u} [Ring R]
  {S : ShortComplex (Sheaf (Opens.grothendieckTopology X) (ModuleCat.{u} R))}

/-- The presheaf cokernel $`F_1 \longrightarrow F_2 \longrightarrow F_2 / F_1` of the first map of a
sequence of sheaves. -/
private abbrev presheafCokernelSequence (S : ShortComplex
    (Sheaf (Opens.grothendieckTopology X) (ModuleCat.{u} R))) :
    ShortComplex ((Opens X)ᵒᵖ ⥤ ModuleCat.{u} R) :=
  ShortComplex.mk S.f.hom (cokernel.π S.f.hom) (cokernel.condition _)

/-- The canonical map from the presheaf cokernel of $`F_1 \longrightarrow F_2` to $`F_3`. -/
private abbrev cokernelToX₃ (S : ShortComplex
    (Sheaf (Opens.grothendieckTopology X) (ModuleCat.{u} R))) :
    cokernel S.f.hom ⟶ S.X₃.obj :=
  cokernel.desc S.f.hom S.g.hom (S.map (sheafToPresheaf _ _)).zero

@[reassoc]
private lemma cokernel_π_cokernelToX₃ (S : ShortComplex
    (Sheaf (Opens.grothendieckTopology X) (ModuleCat.{u} R))) :
    cokernel.π S.f.hom ≫ cokernelToX₃ S = S.g.hom :=
  cokernel.π_desc _ _ _

private lemma presheafCokernelSequence_shortExact (hS : S.ShortExact) :
    (presheafCokernelSequence S).ShortExact :=
  have := hS.mono_f
  have : Mono S.f.hom := (sheafToPresheaf _ _).map_mono S.f
  { exact := ShortComplex.exact_cokernel S.f.hom }

private lemma presheafCokernelSequence_map_shortExact (hS : S.ShortExact)
    (U : PointOpenCover X) :
    ((presheafCokernelSequence S).map (cechComplexFunctor U.opens)).ShortExact :=
  (presheafCokernelSequence_shortExact hS).map_of_exact _

/-- The long exact sequence starts with a monomorphism $`H^0(X, F_1) \longrightarrow H^0(X, F_2)`.
This holds on every topological space {lean}`X`. -/
theorem mono_cechCohomology_map_zero (hS : S.ShortExact) :
    Mono ((cechCohomology X (ModuleCat.{u} R) 0).map S.f.hom) :=
  TauCeti.CategoryTheory.mono_cechCohomology_map_zero (S := presheafCokernelSequence S)
    PointOpenCover.toFormalCoproduct (fun _ _ h ↦ h) (presheafCokernelSequence_map_shortExact hS)

/-- On an open cover {lean}`U` for which the sequence of Čech complexes of
$`0 \longrightarrow F_1 \longrightarrow F_2 \longrightarrow F_3 \longrightarrow 0` is short exact,
the map from the Čech complex of the presheaf cokernel of $`F_1 \longrightarrow F_2` to that of
$`F_3` is an isomorphism: both are cokernels of the same map of Čech complexes. -/
private lemma isIso_cechComplexFunctor_map_cokernelToX₃ {ι : Type u} (U : ι → Opens X)
    (hSU : ((S.map (sheafToPresheaf _ _)).map (cechComplexFunctor U)).ShortExact)
    (hS : S.ShortExact) :
    IsIso ((cechComplexFunctor U).map (cokernelToX₃ S)) := by
  let hT := (presheafCokernelSequence_shortExact hS).map_of_exact (cechComplexFunctor U)
  let e := IsColimit.coconePointUniqueUpToIso hT.gIsCokernel hSU.gIsCokernel
  have he : e.hom = (cechComplexFunctor U).map (cokernelToX₃ S) := by
    have := hT.epi_g
    refine (cancel_epi ((cechComplexFunctor U).map (cokernel.π S.f.hom))).1 ?_
    rw [← Functor.map_comp, cokernel_π_cokernelToX₃]
    exact IsColimit.comp_coconePointUniqueUpToIso_hom hT.gIsCokernel hSU.gIsCokernel
      WalkingParallelPair.one
  exact he ▸ inferInstance

variable [HasSheafify (Opens.grothendieckTopology X) (ModuleCat.{u} R)]
  [ParacompactSpace X] [NormalSpace X]
  [(Opens.grothendieckTopology X).WEqualsLocallyBijective (ModuleCat.{u} R)]

/-- The map from the presheaf cokernel of $`F_1 \longrightarrow F_2` to $`F_3` induces isomorphisms
on Čech cohomology. -/
private lemma isIso_cechCohomology_map_cokernelToX₃ (hS : S.ShortExact) (n : ℕ) :
    IsIso ((cechCohomology X (ModuleCat.{u} R) n).map (cokernelToX₃ S)) := by
  have := hS.isIso_presheafToSheaf_map_cokernelDesc
  refine isIso_cechCohomology_map_of_isIso_sheafification _ ?_ ?_ n
  · exact IsZero.of_epi ((cokernel.π S.f.hom).app (Opposite.op ⊥))
      (TopCat.Sheaf.isTerminalOfEqEmpty S.X₂ rfl).isZero
  · exact (TopCat.Sheaf.isTerminalOfEqEmpty S.X₃ rfl).isZero

/-- *The connecting map of Čech cohomology* for a short exact sequence
$`0 \longrightarrow F_1 \longrightarrow F_2 \longrightarrow F_3 \longrightarrow 0` of sheaves of
modules on a paracompact normal space: the map $`H^n(X, F_3) \longrightarrow H^{n+1}(X, F_1)`. It is
characterized by
{forward}`CategoryTheory.ShortComplex.ShortExact.cechCohomologyδ_naturality_of_presheaf`. -/
def cechCohomologyδ (hS : S.ShortExact) (n : ℕ) :
    (cechCohomology X (ModuleCat.{u} R) n).obj S.X₃.obj ⟶
      (cechCohomology X (ModuleCat.{u} R) (n + 1)).obj S.X₁.obj :=
  have := isIso_cechCohomology_map_cokernelToX₃ hS n
  inv ((cechCohomology X (ModuleCat.{u} R) n).map (cokernelToX₃ S)) ≫
    TauCeti.CategoryTheory.cechCohomologyδ (S := presheafCokernelSequence S)
      PointOpenCover.toFormalCoproduct (fun _ _ h ↦ h)
      (presheafCokernelSequence_map_shortExact hS) n

/-- The connecting map of the presheaf cokernel sequence is the sheaf connecting map after the
map induced by $`F_2 / F_1 \longrightarrow F_3`. -/
@[reassoc]
private lemma cechCohomology_map_cokernelToX₃_comp_δ (hS : S.ShortExact) (n : ℕ) :
    (cechCohomology X (ModuleCat.{u} R) n).map (cokernelToX₃ S) ≫ hS.cechCohomologyδ n =
      TauCeti.CategoryTheory.cechCohomologyδ (S := presheafCokernelSequence S)
        PointOpenCover.toFormalCoproduct (fun _ _ h ↦ h)
        (presheafCokernelSequence_map_shortExact hS) n := by
  have := isIso_cechCohomology_map_cokernelToX₃ hS n
  rw [cechCohomologyδ, IsIso.hom_inv_id_assoc]

/-- *Characterization of the connecting map.* For a short exact sequence {lean}`T` of presheaves of
modules mapping to the sequence of underlying presheaves of
$`0 \longrightarrow F_1 \longrightarrow F_2 \longrightarrow F_3 \longrightarrow 0`, the Čech
connecting map of {lean}`T` is compatible with that of the sheaves. Taking for {lean}`T` the
presheaf cokernel of $`F_1 \longrightarrow F_2` determines
{name}`CategoryTheory.ShortComplex.ShortExact.cechCohomologyδ`, as the map from that cokernel to
$`F_3` induces isomorphisms on Čech cohomology. -/
@[reassoc]
theorem cechCohomologyδ_naturality_of_presheaf (hS : S.ShortExact)
    {T : ShortComplex ((Opens X)ᵒᵖ ⥤ ModuleCat.{u} R)} (hT : T.ShortExact)
    (φ : T ⟶ S.map (sheafToPresheaf _ _)) (n : ℕ) :
    TauCeti.CategoryTheory.cechCohomologyδ (S := T) PointOpenCover.toFormalCoproduct
        (fun _ _ h ↦ h) (fun U : PointOpenCover X ↦ hT.map_of_exact (cechComplexFunctor U.opens))
        n ≫ (cechCohomology X (ModuleCat.{u} R) (n + 1)).map φ.τ₁ =
      (cechCohomology X (ModuleCat.{u} R) n).map φ.τ₃ ≫ hS.cechCohomologyδ n := by
  have := hT.epi_g
  have hk : T.f ≫ φ.τ₂ ≫ cokernel.π S.f.hom = 0 := by
    rw [← reassoc_of% φ.comm₁₂]
    -- the underlying presheaf map `(S.map (sheafToPresheaf _ _)).f` is `S.f.hom`
    exact (φ.τ₁ ≫= cokernel.condition S.f.hom).trans comp_zero
  -- `φ` factors through the presheaf cokernel sequence of `F₁ ⟶ F₂`
  let k := hT.gIsCokernel.desc (CokernelCofork.ofπ _ hk)
  have hgk : T.g ≫ k = φ.τ₂ ≫ cokernel.π S.f.hom :=
    hT.gIsCokernel.fac (CokernelCofork.ofπ _ hk) WalkingParallelPair.one
  let ψ : T ⟶ presheafCokernelSequence S :=
    { τ₁ := φ.τ₁
      τ₂ := φ.τ₂
      τ₃ := k
      comm₁₂ := φ.comm₁₂
      comm₂₃ := hgk.symm }
  have hkc : k ≫ cokernelToX₃ S = φ.τ₃ := by
    rw [← cancel_epi T.g, reassoc_of% hgk, cokernel.π_desc]
    exact φ.comm₂₃
  have h := TauCeti.CategoryTheory.cechCohomologyδ_naturality (S := T)
    PointOpenCover.toFormalCoproduct (fun _ _ h ↦ h)
    (fun U : PointOpenCover X ↦ hT.map_of_exact (cechComplexFunctor U.opens))
    (presheafCokernelSequence_map_shortExact hS) ψ n
  have h' : (cechCohomology X (ModuleCat.{u} R) n).map φ.τ₃ ≫ hS.cechCohomologyδ n =
      (cechCohomology X (ModuleCat.{u} R) n).map ψ.τ₃ ≫
        TauCeti.CategoryTheory.cechCohomologyδ (S := presheafCokernelSequence S)
          PointOpenCover.toFormalCoproduct (fun _ _ h ↦ h)
          (presheafCokernelSequence_map_shortExact hS) n := by
    rw [← hkc, Functor.map_comp, Category.assoc, cechCohomology_map_cokernelToX₃_comp_δ]
  exact h.trans h'.symm

/-- *Naturality of the connecting map* in morphisms of short exact sequences of sheaves. -/
@[reassoc]
theorem cechCohomologyδ_naturality (hS : S.ShortExact)
    {S' : ShortComplex (Sheaf (Opens.grothendieckTopology X) (ModuleCat.{u} R))}
    (hS' : S'.ShortExact) (φ : S ⟶ S') (n : ℕ) :
    hS.cechCohomologyδ n ≫ (cechCohomology X (ModuleCat.{u} R) (n + 1)).map φ.τ₁.hom =
      (cechCohomology X (ModuleCat.{u} R) n).map φ.τ₃.hom ≫ hS'.cechCohomologyδ n := by
  let χ : presheafCokernelSequence S ⟶ S'.map (sheafToPresheaf _ _) :=
    { τ₁ := φ.τ₁.hom
      τ₂ := φ.τ₂.hom
      τ₃ := cokernelToX₃ S ≫ φ.τ₃.hom
      comm₁₂ := congrArg (sheafToPresheaf _ _).map φ.comm₁₂
      comm₂₃ := by
        rw [cokernel.π_desc_assoc]
        exact congrArg (sheafToPresheaf _ _).map φ.comm₂₃ }
  have h := hS'.cechCohomologyδ_naturality_of_presheaf (presheafCokernelSequence_shortExact hS) χ n
  have := isIso_cechCohomology_map_cokernelToX₃ hS n
  rw [← cancel_epi ((cechCohomology X (ModuleCat.{u} R) n).map (cokernelToX₃ S)),
    cechCohomology_map_cokernelToX₃_comp_δ_assoc, ← Functor.map_comp_assoc]
  exact h

/-- *The connecting map on a fixed cover.* Let {lean}`U` be a $`u`-small open cover of {lean}`X` for
which the Čech complexes of
$`0 \longrightarrow F_1 \longrightarrow F_2 \longrightarrow F_3 \longrightarrow 0` form a short
exact sequence, for instance one on whose finite intersections $`F_1` has no first cohomology. Then
the connecting map of these Čech complexes is compatible with the connecting map
{name}`CategoryTheory.ShortComplex.ShortExact.cechCohomologyδ` of cover-colimit Čech cohomology,
through the maps {name}`TauCeti.Topology.toCechCohomology` of {lean}`U`. -/
@[reassoc]
theorem δ_comp_toCechCohomology_app (hS : S.ShortExact) {ι : Type u} (U : ι → Opens X)
    (hU : IsOpenCover U)
    (hSU : ((S.map (sheafToPresheaf _ _)).map (cechComplexFunctor U)).ShortExact) (n : ℕ) :
    hSU.δ n (n + 1) rfl ≫ (toCechCohomology (ModuleCat.{u} R) (n + 1) U hU).app S.X₁.obj =
      (toCechCohomology (ModuleCat.{u} R) n U hU).app S.X₃.obj ≫ hS.cechCohomologyδ n := by
  let T := presheafCokernelSequence S
  have hT := presheafCokernelSequence_shortExact hS
  have hTU := hT.map_of_exact (cechComplexFunctor U)
  -- the presheaf cokernel sequence maps to the sequence of underlying presheaves
  let φ : T ⟶ S.map (sheafToPresheaf _ _) :=
    { τ₁ := 𝟙 _
      τ₂ := 𝟙 _
      τ₃ := cokernelToX₃ S
      comm₁₂ := (Category.id_comp _).trans (Category.comp_id _).symm
      comm₂₃ := (Category.id_comp _).trans (cokernel_π_cokernelToX₃ S).symm }
  have hc := isIso_cechComplexFunctor_map_cokernelToX₃ U hSU hS
  -- on `U`, the connecting maps of `T` and of `F₁ ⟶ F₂ ⟶ F₃` agree through `φ`
  have h₁ : hTU.δ n (n + 1) rfl = HomologicalComplex.homologyMap
      ((cechComplexFunctor U).map (cokernelToX₃ S)) n ≫ hSU.δ n (n + 1) rfl := by
    simpa [φ] using HomologicalComplex.HomologySequence.δ_naturality
      ((cechComplexFunctor U).mapShortComplex.map φ) hTU hSU n (n + 1) rfl
  -- the fixed-cover connecting map of `T` passes to the colimit connecting map of `T`
  have h₂ := TauCeti.CategoryTheory.δ_comp_toCechCohomology_app (S := T)
    PointOpenCover.toFormalCoproduct (fun _ _ h ↦ h)
    (fun W : PointOpenCover X ↦ hT.map_of_exact (cechComplexFunctor W.opens))
    (FormalCoproduct.mk ι U) (PointOpenCover.exists_refinement U hU) hTU n
  -- the colimit connecting maps of `T` and of `F₁ ⟶ F₂ ⟶ F₃` agree through `φ`
  have h₃ := hS.cechCohomologyδ_naturality_of_presheaf hT φ n
  rw [CategoryTheory.Functor.map_id, Category.comp_id] at h₃
  rw [← cancel_epi (HomologicalComplex.homologyMap ((cechComplexFunctor U).map (cokernelToX₃ S)) n),
    ← reassoc_of% h₁, toCechCohomology_def, toCechCohomology_def]
  refine h₂.trans ?_
  rw [h₃]
  exact ((TauCeti.CategoryTheory.toCechCohomology (ModuleCat.{u} R) _ _ n _ _).naturality_assoc
    (cokernelToX₃ S) _).symm

/-- The map $`H^n(X, F_2) \longrightarrow H^n(X, F_3)` followed by the connecting map is zero. -/
@[reassoc (attr := simp)]
theorem cechCohomology_comp_δ (hS : S.ShortExact) (n : ℕ) :
    (cechCohomology X (ModuleCat.{u} R) n).map S.g.hom ≫ hS.cechCohomologyδ n = 0 := by
  rw [← cokernel_π_cokernelToX₃, Functor.map_comp, Category.assoc,
    cechCohomology_map_cokernelToX₃_comp_δ]
  exact TauCeti.CategoryTheory.cechCohomology_comp_δ (S := presheafCokernelSequence S)
    PointOpenCover.toFormalCoproduct (fun _ _ h ↦ h) (presheafCokernelSequence_map_shortExact hS) n

/-- The connecting map followed by the map $`H^{n+1}(X, F_1) \longrightarrow H^{n+1}(X, F_2)` is
zero. -/
@[reassoc (attr := simp)]
theorem cechCohomologyδ_comp (hS : S.ShortExact) (n : ℕ) :
    hS.cechCohomologyδ n ≫ (cechCohomology X (ModuleCat.{u} R) (n + 1)).map S.f.hom = 0 := by
  rw [cechCohomologyδ, Category.assoc]
  exact (_ ≫= TauCeti.CategoryTheory.cechCohomologyδ_comp (S := presheafCokernelSequence S)
    PointOpenCover.toFormalCoproduct (fun _ _ h ↦ h)
    (presheafCokernelSequence_map_shortExact hS) n).trans comp_zero

/-- Exactness of $`H^n(X, F_1) \longrightarrow H^n(X, F_2) \longrightarrow H^n(X, F_3)`. -/
theorem cechCohomology_exact₂ (hS : S.ShortExact) (n : ℕ) :
    (S.map (sheafToPresheaf _ _ ⋙ cechCohomology X (ModuleCat.{u} R) n)).Exact := by
  have := isIso_cechCohomology_map_cokernelToX₃ hS n
  have h := TauCeti.CategoryTheory.cechCohomology_exact₂ (S := presheafCokernelSequence S)
    PointOpenCover.toFormalCoproduct (fun _ _ h ↦ h) (presheafCokernelSequence_map_shortExact hS) n
  refine ShortComplex.exact_of_iso ?_ h
  refine ShortComplex.isoMk (Iso.refl _) (Iso.refl _)
    (asIso ((cechCohomology X (ModuleCat.{u} R) n).map (cokernelToX₃ S))) ?_ ?_
  · simp
  · simp [← Functor.map_comp]

/-- Exactness of $`H^n(X, F_2) \longrightarrow H^n(X, F_3) \longrightarrow H^{n+1}(X, F_1)`. -/
theorem cechCohomology_exact₃ (hS : S.ShortExact) (n : ℕ) :
    (ShortComplex.mk _ _ (hS.cechCohomology_comp_δ n)).Exact := by
  have := isIso_cechCohomology_map_cokernelToX₃ hS n
  have h := TauCeti.CategoryTheory.cechCohomology_exact₃ (S := presheafCokernelSequence S)
    PointOpenCover.toFormalCoproduct (fun _ _ h ↦ h) (presheafCokernelSequence_map_shortExact hS) n
  refine ShortComplex.exact_of_iso ?_ h
  refine ShortComplex.isoMk (Iso.refl _)
    (asIso ((cechCohomology X (ModuleCat.{u} R) n).map (cokernelToX₃ S))) (Iso.refl _) ?_ ?_
  · simp [← Functor.map_comp]
  · simp [cechCohomology_map_cokernelToX₃_comp_δ]

/-- Exactness of $`H^n(X, F_3) \longrightarrow H^{n+1}(X, F_1) \longrightarrow H^{n+1}(X, F_2)`. -/
theorem cechCohomology_exact₁ (hS : S.ShortExact) (n : ℕ) :
    (ShortComplex.mk _ _ (hS.cechCohomologyδ_comp n)).Exact := by
  have := isIso_cechCohomology_map_cokernelToX₃ hS n
  have h := TauCeti.CategoryTheory.cechCohomology_exact₁ (S := presheafCokernelSequence S)
    PointOpenCover.toFormalCoproduct (fun _ _ h ↦ h) (presheafCokernelSequence_map_shortExact hS) n
  refine ShortComplex.exact_of_iso ?_ h
  refine ShortComplex.isoMk
    (asIso ((cechCohomology X (ModuleCat.{u} R) n).map (cokernelToX₃ S))) (Iso.refl _)
    (Iso.refl _) ?_ ?_
  · simp [cechCohomology_map_cokernelToX₃_comp_δ]
  · simp

end CategoryTheory.ShortComplex.ShortExact

/-! ### Dimension shifting on compact spaces

Flasque sheaves have no higher Čech cohomology on compact spaces
({name}`TauCeti.Topology.isZero_cechCohomology_succ_of_isFlasque`), where finite covers are cofinal.
-/

namespace CategoryTheory.ShortComplex.ShortExact

variable {X : TopCat.{u}} {R : Type u} [Ring R]
  {S : ShortComplex (Sheaf (Opens.grothendieckTopology X) (ModuleCat.{u} R))}
  [HasSheafify (Opens.grothendieckTopology X) (ModuleCat.{u} R)]
  [CompactSpace X] [NormalSpace X]
  [(Opens.grothendieckTopology X).WEqualsLocallyBijective (ModuleCat.{u} R)]

/-- *Dimension shifting.* On a compact normal space, if the middle term of
$`0 \longrightarrow F_1 \longrightarrow F_2 \longrightarrow F_3 \longrightarrow 0` is flasque, the
connecting map $`H^{n+1}(X, F_3) \longrightarrow H^{n+2}(X, F_1)` is an isomorphism. -/
theorem isIso_cechCohomologyδ_succ_of_isFlasque (hS : S.ShortExact)
    [TopCat.Presheaf.IsFlasque S.X₂.obj] (n : ℕ) :
    IsIso (hS.cechCohomologyδ (n + 1)) := by
  have : Mono (hS.cechCohomologyδ (n + 1)) :=
    (ShortComplex.exact_iff_mono _
      ((isZero_cechCohomology_succ_of_isFlasque S.X₂ n).eq_of_src _ _)).1
      (hS.cechCohomology_exact₃ (n + 1))
  have : Epi (hS.cechCohomologyδ (n + 1)) :=
    (ShortComplex.exact_iff_epi _
      ((isZero_cechCohomology_succ_of_isFlasque S.X₂ (n + 1)).eq_of_tgt _ _)).1
      (hS.cechCohomology_exact₁ (n + 1))
  exact isIso_of_mono_of_epi _

/-- *Dimension shifting in degree zero.* On a compact normal space, if the middle term of
$`0 \longrightarrow F_1 \longrightarrow F_2 \longrightarrow F_3 \longrightarrow 0` is flasque, the
connecting map $`H^0(X, F_3) \longrightarrow H^1(X, F_1)` is an epimorphism; its kernel is the image
of $`H^0(X, F_2)` ({name}`CategoryTheory.ShortComplex.ShortExact.cechCohomology_exact₃`). -/
theorem epi_cechCohomologyδ_zero_of_isFlasque (hS : S.ShortExact)
    [TopCat.Presheaf.IsFlasque S.X₂.obj] :
    Epi (hS.cechCohomologyδ 0) :=
  (ShortComplex.exact_iff_epi _
    ((isZero_cechCohomology_succ_of_isFlasque S.X₂ 0).eq_of_tgt _ _)).1
    (hS.cechCohomology_exact₁ 0)

end CategoryTheory.ShortComplex.ShortExact
