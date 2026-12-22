/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.HomotopyCategory.DegreewiseSplit
public import Mathlib.Algebra.Homology.HomotopyCategory.ShortExact
public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.HomotopyCategory.Triangulated
public import Mathlib.CategoryTheory.Abelian.Refinements
public import TauCeti.Algebra.Homology.Embedding.ExtendHomology.Sequence
public import TauCeti.Algebra.Homology.HomotopyCategory.MappingCone
public import TauCeti.Algebra.Homology.HomotopyCategory.ShiftSequence
public import TauCeti.Algebra.Homology.ShortComplex.ShortExact
public import TauCeti.CategoryTheory.Limits.Shapes.Biproduct.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Mapping cones and short exact sequences of cochain complexes

For composable morphisms $`a : X \longrightarrow Y` and $`b : Y \longrightarrow Z` of cochain
complexes in an abelian category, Mathlib's triangle of mapping cones
$`\operatorname{cone}(a) \longrightarrow \operatorname{cone}(a \gg b) \longrightarrow \operatorname{cone}(b) \longrightarrow \operatorname{cone}(a)[1]`
($`\operatorname{mappingConeCompTriangle}(a, b)`) is compared with the sequence of cokernels
$`\operatorname{cokernel}(a) \longrightarrow \operatorname{cokernel}(a \gg b) \longrightarrow \operatorname{cokernel}(b)`
through the canonical maps
{name (full := CochainComplex.mappingCone.descShortComplex)}`mappingCone.descShortComplex` from the
mapping cones to the cokernels. When $`b` is a monomorphism, the latter sequence is short exact, and
the map in cohomology induced by the third morphism of the triangle is the connecting map of that
short exact sequence ({forward}`CochainComplex.mappingCone.shiftMap_mappingConeCompTriangle_mor₃`).
This extends Mathlib's
{name (full := CochainComplex.mappingCone.homologySequenceδ_triangleh)}`mappingCone.homologySequenceδ_triangleh`,
which is the case $`a = 0`.

The file also records a form of Mathlib's
{name (full := CochainComplex.mappingCone.quasiIso_descShortComplex)}`mappingCone.quasiIso_descShortComplex`
for maps out of the mapping cone that are only known to factor through the cokernel: for a short
exact sequence $`0 \longrightarrow X_1 \longrightarrow X_2 \longrightarrow X_3 \longrightarrow 0`, a
map $`\operatorname{mappingCone}(X_1 \longrightarrow X_2) \longrightarrow W` vanishing on $`X_1` and
given on $`X_2` by $`X_2 \longrightarrow X_3 \longrightarrow W` for a quasi-isomorphism
$`X_3 \longrightarrow W` is a quasi-isomorphism
({forward}`CochainComplex.mappingCone.quasiIso_desc_of_shortExact`). This is how a three-term
sequence which is short exact only up to a quasi-isomorphism, such as a Mayer–Vietoris sequence of
singular chains, is shown to have acyclic total complex. In particular, extension by zero along an
embedding into {lean}`ComplexShape.up ℤ` carries a sequence
$`P_4 \longrightarrow P_2 \boxplus P_3 \longrightarrow P_1` of homological complexes, with
monomorphic first map $`(f_2, -f_3)` and second map $`g_2 + g_3` inducing a quasi-isomorphism from
its cokernel, to one whose Mayer–Vietoris map out of the mapping cone of $`(f_2, f_3)` is a
quasi-isomorphism
({forward}`CochainComplex.mappingCone.quasiIso_desc_extendMap_of_quasiIso_cokernelDesc`).

Finally, mapping cones carry short exact sequences to short exact sequences. For a morphism
$`\varphi : S_1 \longrightarrow S_2` of short exact sequences of cochain complexes, the mapping
cones of its three components, with the maps of mapping cones induced by $`S_1` and $`S_2`, form a
short exact sequence ({forward}`CochainComplex.mappingCone.shortExact_mapShortComplex`): in degree
$`n` it is the direct sum of the sequences of $`S_1` in degree $`n + 1` and of $`S_2` in degree
$`n`. And for a natural transformation $`\tau : F \longrightarrow G` of functors with values in
cochain complexes, Mathlib's degreewise split short exact sequences
$`L \longrightarrow \operatorname{cone}(\varphi) \longrightarrow K[1]`
({name}`CochainComplex.mappingCone.triangleRotateShortComplex`) of the components of $`\tau` form
the short exact sequence $`G \longrightarrow \operatorname{cone}(\tau) \longrightarrow F[1]` of
functors ({forward}`CategoryTheory.NatTrans.shortExact_mappingConeInrShortComplex`).

The long exact cohomology sequence of
$`L \longrightarrow \operatorname{cone}(\varphi) \longrightarrow K[1]` shows that the mapping cone
of $`\varphi : K \longrightarrow L` is exact in degree $`i` as soon as $`L` is exact in degree $`i`
and $`K` is exact in degree $`i + 1` ({forward}`CochainComplex.exactAt_mappingCone`). This is how a
lower bound on the degrees in which $`K` and $`L` have cohomology passes to the mapping cone,
lowered by one. More precisely, {forward}`CochainComplex.exactAt_mappingCone_iff` detects exactness
from epimorphicity and monomorphicity of the two adjacent cohomology maps (adapted from Christian
Merten's [Tau Ceti #43025](https://github.com/TauCetiProject/TauCeti/pull/43025)).
-/

public section

open CategoryTheory Limits HomotopyCategory

namespace CochainComplex.mappingCone

variable {C : Type*} [Category* C] [Abelian C] {X Y Z : CochainComplex C ℤ} (a : X ⟶ Y)
  (b : Y ⟶ Z) [Mono b]

/-- The map in cohomology induced by the third morphism
$`\operatorname{cone}(b) \longrightarrow \operatorname{cone}(a)[1]` of the triangle of mapping cones
of {lean}`a` and {lean}`b`, read through the canonical maps
$`\operatorname{cone}(a) \longrightarrow \operatorname{cokernel}(a)` and
$`\operatorname{cone}(b) \longrightarrow \operatorname{cokernel}(b)` (the latter a
quasi-isomorphism, as {lean}`b` is a monomorphism), is the connecting map of the short exact
sequence
$`\operatorname{cokernel}(a) \longrightarrow \operatorname{cokernel}(a \gg b) \longrightarrow \operatorname{cokernel}(b)`.
-/
lemma shiftMap_mappingConeCompTriangle_mor₃ (n₀ n₁ : ℤ) (h : 1 + n₀ = n₁) :
    (HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) 0).shiftMap
        (mappingConeCompTriangle a b).mor₃ n₀ n₁ h ≫
      HomologicalComplex.homologyMap
        (descShortComplex (ShortComplex.cokernelSequence a)) n₁ =
    HomologicalComplex.homologyMap
        (descShortComplex (ShortComplex.cokernelSequence b)) n₀ ≫
      (TauCeti.cokernelCompSequence_shortExact a b).δ n₀ n₁
        (by simp [← h, add_comm]) := by
  -- The connecting map of the triangle of `b` alone, through `homologySequenceδ_triangleh`.
  have hb := homologySequenceδ_triangleh (TauCeti.cokernelSequence_shortExact b) n₀ n₁ (by lia)
  rw [homologySequenceδ_quotient_mapTriangle_obj] at hb
  have hb' : (HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) 0).shiftMap
      (triangle b).mor₃ n₀ n₁ h =
      HomologicalComplex.homologyMap (descShortComplex (ShortComplex.cokernelSequence b)) n₀ ≫
        (TauCeti.cokernelSequence_shortExact b).δ n₀ n₁ (by simp [← h, add_comm]) := by
    have h₁ := (Iso.cancel_iso_hom_left
      ((homologyFunctorFactors C (ComplexShape.up ℤ) n₀).app (mappingCone b)) _ _).1 hb
    exact (Iso.cancel_iso_inv_right _ _
      ((homologyFunctorFactors C (ComplexShape.up ℤ) n₁).app Y)).1
        (h₁.trans (Category.assoc _ _ _).symm)
  -- The naturality of connecting maps along `(Y ⟶ Z ⟶ cokernel b) ⟶ (cokernel a ⟶ … )`.
  have hnat := HomologicalComplex.HomologySequence.δ_naturality
    (TauCeti.cokernelSequenceToCokernelCompSequence a b) (TauCeti.cokernelSequence_shortExact b)
    (TauCeti.cokernelCompSequence_shortExact a b) n₀ n₁
    (by simp [← h, add_comm])
  simp only [TauCeti.cokernelSequenceToCokernelCompSequence_τ₃,
    TauCeti.cokernelSequenceToCokernelCompSequence_τ₁] at hnat
  have hnat' := hnat.trans ((congrArg (· ≫ _) (HomologicalComplex.homologyMap_id _ n₀)).trans
    (Category.id_comp _))
  -- `Functor.shiftMap_comp`, applied to the third morphism `(triangle b).mor₃ ≫ (inr a)⟦1⟧'`;
  -- `(homologyFunctor 0).shift n₁` is `homologyFunctor n₁` by `homologyFunctor_shift`.
  have hcomp : (HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) 0).shiftMap
      (mappingConeCompTriangle a b).mor₃ n₀ n₁ h =
      (HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) 0).shiftMap
        (triangle b).mor₃ n₀ n₁ h ≫ HomologicalComplex.homologyMap (inr a) n₁ :=
    Functor.shiftMap_comp _ _ _ _ _ _
  have e₁ : HomologicalComplex.homologyMap (inr a) n₁ ≫
      HomologicalComplex.homologyMap (descShortComplex (ShortComplex.cokernelSequence a)) n₁ =
      HomologicalComplex.homologyMap (cokernel.π a) n₁ :=
    (HomologicalComplex.homologyMap_comp _ _ n₁).symm.trans
      (congrArg (HomologicalComplex.homologyMap · n₁)
        (inr_descShortComplex (ShortComplex.cokernelSequence a)))
  rw [hcomp, hb']
  let A := HomologicalComplex.homologyMap (descShortComplex (ShortComplex.cokernelSequence b)) n₀
  let D := (TauCeti.cokernelSequence_shortExact b).δ n₀ n₁ (by simp [← h, add_comm])
  exact (Category.assoc (A ≫ D) _ _).trans <|
    (congrArg (fun t => (A ≫ D) ≫ t) e₁).trans <|
    (Category.assoc A D _).trans (congrArg (fun t => A ≫ t) hnat')

end CochainComplex.mappingCone

namespace CochainComplex.mappingCone

open HomComplex

variable {C : Type*} [Category* C] [Abelian C] {S : ShortComplex (CochainComplex C ℤ)}

/-- For a short exact sequence
$`0 \longrightarrow X_1 \longrightarrow X_2 \longrightarrow X_3 \longrightarrow 0` of cochain
complexes and a quasi-isomorphism $`h : X_3 \longrightarrow W`, the map
$`\operatorname{mappingCone}(X_1 \longrightarrow X_2) \longrightarrow W` which vanishes on $`X_1`
and is $`X_2 \longrightarrow X_3 \longrightarrow W` on $`X_2` is a quasi-isomorphism: it is
{lean}`descShortComplex S ≫ h`. -/
lemma quasiIso_desc_of_shortExact (hS : S.ShortExact) {W : CochainComplex C ℤ} (h : S.X₃ ⟶ W)
    [QuasiIso h] {ψ : S.X₂ ⟶ W} (hψ : S.g ≫ h = ψ)
    (eq : δ (-1) 0 (0 : Cochain S.X₁ W (-1)) = Cochain.ofHom (S.f ≫ ψ)) :
    QuasiIso (desc S.f 0 ψ eq) := by
  have := quasiIso_descShortComplex hS
  have hd : desc S.f 0 ψ eq = descShortComplex S ≫ h := by
    subst hψ
    ext n
    apply ext_from _ (n + 1) n rfl <;> simp [descShortComplex]
  rw [hd]
  infer_instance

/-- Extension by zero along {lean}`e` carries a three-term sequence
$`P_4 \longrightarrow P_2 \boxplus P_3 \longrightarrow P_1` of homological complexes, with
monomorphic first map $`(f_2, -f_3)` and second map $`g_2 + g_3` inducing a quasi-isomorphism from
its cokernel, to one whose Mayer–Vietoris map
$`\operatorname{mappingCone}(E(f_2), E(f_3)) \longrightarrow E(P_1)`, given by $`(E g_2, -E g_3)` as
in {name (scope := "TauCeti.Topology.Sheaves.KSheaf.Homotopy")}`TopCat.KPresheaf.mayerVietorisDesc`,
is a quasi-isomorphism. -/
lemma quasiIso_desc_extendMap_of_quasiIso_cokernelDesc {ι : Type*} {c : ComplexShape ι}
    {P₁ P₂ P₃ P₄ : HomologicalComplex C c} (e : c.Embedding (ComplexShape.up ℤ))
    {f₂ : P₄ ⟶ P₂} {f₃ : P₄ ⟶ P₃} {g₂ : P₂ ⟶ P₁} {g₃ : P₃ ⟶ P₁} {a : P₄ ⟶ P₂ ⊞ P₃}
    {b : P₂ ⊞ P₃ ⟶ P₁} [Mono a]
    (hab : a ≫ b = 0) [QuasiIso (cokernel.desc a b hab)] (ha : a = biprod.lift f₂ (-f₃))
    (hb : b = biprod.desc g₂ g₃)
    (eq : δ (-1) 0 (0 : Cochain _ _ (-1)) = Cochain.ofHom
      (biprod.lift (HomologicalComplex.extendMap f₂ e) (HomologicalComplex.extendMap f₃ e) ≫
        biprod.desc (HomologicalComplex.extendMap g₂ e) (-HomologicalComplex.extendMap g₃ e))) :
    QuasiIso (desc (biprod.lift (HomologicalComplex.extendMap f₂ e)
      (HomologicalComplex.extendMap f₃ e)) 0
      (biprod.desc (HomologicalComplex.extendMap g₂ e) (-HomologicalComplex.extendMap g₃ e))
        eq) := by
  subst hb
  let E := e.extendFunctor C
  -- the twisted comparison `θ` carries `E a` and `E (g₂ + g₃)` to the maps of the conclusion
  let θ := E.mapBiprodNegIso P₂ P₃
  have hφ : E.map a ≫ θ.hom = biprod.lift (E.map f₂) (E.map f₃) := by
    subst ha
    refine biprod.hom_ext _ _ ?_ ?_ <;> simp [θ, ← E.map_comp]
  have hψ : (θ.inv ≫ E.map (cokernel.π a)) ≫ E.map (cokernel.desc _ _ hab) =
      biprod.desc (E.map g₂) (-E.map g₃) := by
    rw [Category.assoc, ← E.map_comp, cokernel.π_desc, Iso.inv_comp_eq]
    simp [θ, biprod.desc_eq]
  -- so the sequence of the conclusion is short exact up to `E (cokernel a) ⟶ E P₁`
  let S := ShortComplex.mk (biprod.lift (E.map f₂) (E.map f₃)) (θ.inv ≫ E.map (cokernel.π a))
    (by rw [← hφ]; simp [← E.map_comp])
  have hS : S.ShortExact := ShortComplex.shortExact_of_iso
    (ShortComplex.isoMk (S₁ := (ShortComplex.cokernelSequence a).map E) (Iso.refl _) θ
      (Iso.refl _) ((Category.id_comp _).trans hφ.symm)
      ((θ.hom_inv_id_assoc _).trans (Category.comp_id _).symm))
    ((TauCeti.cokernelSequence_shortExact _).extend e)
  have : QuasiIso (E.map (cokernel.desc _ _ hab)) := by
    simp only [E, ComplexShape.Embedding.extendFunctor_map]
    infer_instance
  exact quasiIso_desc_of_shortExact hS _ hψ eq

end CochainComplex.mappingCone

/-! ## Short exact sequences of mapping cones -/

namespace CochainComplex.mappingCone

open HomComplex

variable {C : Type*} [Category* C]

section MapShortComplex

section Preadditive

variable [Preadditive C] [HasBinaryBiproducts C] {S₁ S₂ : ShortComplex (CochainComplex C ℤ)}
  (φ : S₁ ⟶ S₂)

/-- The mapping cones
$`\operatorname{cone}(\varphi_1) \longrightarrow \operatorname{cone}(\varphi_2) \longrightarrow \operatorname{cone}(\varphi_3)`
of the components of a morphism $`\varphi : S_1 \longrightarrow S_2` of short complexes of cochain
complexes, with the maps of mapping cones induced by the maps of {lean}`S₁` and {lean}`S₂`. -/
@[expose, simps]
noncomputable def mapShortComplex : ShortComplex (CochainComplex C ℤ) :=
  ShortComplex.mk (map φ.τ₁ φ.τ₂ S₁.f S₂.f φ.comm₁₂) (map φ.τ₂ φ.τ₃ S₁.g S₂.g φ.comm₂₃) (by
    have h₁ (p : ℤ) : S₁.f.f p ≫ S₁.g.f p = 0 := by
      rw [← HomologicalComplex.comp_f, S₁.zero, HomologicalComplex.zero_f]
    have h₂ (p : ℤ) : S₂.f.f p ≫ S₂.g.f p = 0 := by
      rw [← HomologicalComplex.comp_f, S₂.zero, HomologicalComplex.zero_f]
    ext n
    apply ext_from _ (n + 1) n rfl <;> simp [reassoc_of% h₁, reassoc_of% h₂])

end Preadditive

variable [Abelian C] {S₁ S₂ : ShortComplex (CochainComplex C ℤ)} (φ : S₁ ⟶ S₂)

/-- *Mapping cones of a morphism of short exact sequences form a short exact sequence.* In degree
$`n` the sequence of mapping cones is the direct sum of the sequences of {lean}`S₁` in degree
$`n + 1` and of {lean}`S₂` in degree $`n`. -/
lemma shortExact_mapShortComplex (h₁ : S₁.ShortExact) (h₂ : S₂.ShortExact) :
    (mapShortComplex φ).ShortExact := by
  refine HomologicalComplex.shortExact_of_degreewise_shortExact _ fun n ↦ ?_
  -- Unfold the degree `n` evaluation of `mapShortComplex φ` (by definition) to the short complex
  -- of the degree `n` components of the two maps of mapping cones, so that the hypotheses below
  -- can be stated with `map`; `dsimp only` with the `mapShortComplex` simp lemmas instead leaves a
  -- goal on which the later `simpa` normalisations of these hypotheses no longer fire.
  change (ShortComplex.mk ((map φ.τ₁ φ.τ₂ S₁.f S₂.f φ.comm₁₂).f n)
    ((map φ.τ₂ φ.τ₃ S₁.g S₂.g φ.comm₂₃).f n) _).ShortExact
  have e₁ := (HomologicalComplex.shortExact_iff_degreewise_shortExact S₁).1 h₁ (n + 1)
  have e₂ := (HomologicalComplex.shortExact_iff_degreewise_shortExact S₂).1 h₂ n
  have : Mono (S₁.f.f (n + 1)) := e₁.mono_f
  have : Mono (S₂.f.f n) := e₂.mono_f
  have : Epi (S₁.g.f (n + 1)) := e₁.epi_g
  have : Epi (S₂.g.f n) := e₂.epi_g
  refine ShortComplex.ShortExact.mk' ?_ ?_ ?_
  · rw [ShortComplex.exact_iff_exact_up_to_refinements]
    intro A x₂ (hx₂ : x₂ ≫ (map φ.τ₂ φ.τ₃ S₁.g S₂.g φ.comm₂₃).f n = 0)
    -- lift the two components of `x₂` along `S₁.f` and `S₂.f`, up to refinements
    obtain ⟨A₁, π₁, _, y₁, hy₁⟩ := e₁.exact.exact_up_to_refinements
      (x₂ ≫ (fst φ.τ₂).val.v n (n + 1) rfl) (by simpa using hx₂ =≫ (fst φ.τ₃).val.v n (n + 1) rfl)
    obtain ⟨A₂, π₂, _, y₂, hy₂⟩ := e₂.exact.exact_up_to_refinements
      (π₁ ≫ x₂ ≫ (snd φ.τ₂).v n n (add_zero n))
      (by simpa using π₁ ≫= hx₂ =≫ (snd φ.τ₃).v n n (add_zero n))
    refine ⟨A₂, π₂ ≫ π₁, inferInstance,
      π₂ ≫ y₁ ≫ (inl φ.τ₁).v (n + 1) n (by lia) + y₂ ≫ (inr φ.τ₁).f n, ?_⟩
    apply ext_to φ.τ₂ n (n + 1) rfl
    · simpa using π₂ ≫= hy₁
    · simpa using hy₂
  · rw [Preadditive.mono_iff_cancel_zero]
    intro A x (hx : x ≫ (map φ.τ₁ φ.τ₂ S₁.f S₂.f φ.comm₁₂).f n = 0)
    apply ext_to φ.τ₁ n (n + 1) rfl
    · rw [← cancel_mono (S₁.f.f (n + 1))]
      simpa using hx =≫ (fst φ.τ₂).val.v n (n + 1) rfl
    · rw [← cancel_mono (S₂.f.f n)]
      simpa using hx =≫ (snd φ.τ₂).v n n (add_zero n)
  · rw [epi_iff_surjective_up_to_refinements]
    intro A y
    -- lift the two components of `y` along `S₁.g` and `S₂.g`, up to refinements
    obtain ⟨A₁, π₁, _, a, ha⟩ := surjective_up_to_refinements_of_epi (S₁.g.f (n + 1))
      (y ≫ (fst φ.τ₃).val.v n (n + 1) rfl)
    obtain ⟨A₂, π₂, _, b, hb⟩ := surjective_up_to_refinements_of_epi (S₂.g.f n)
      (π₁ ≫ y ≫ (snd φ.τ₃).v n n (add_zero n))
    refine ⟨A₂, π₂ ≫ π₁, inferInstance,
      π₂ ≫ a ≫ (inl φ.τ₂).v (n + 1) n (by lia) + b ≫ (inr φ.τ₂).f n, ?_⟩
    apply ext_to φ.τ₃ n (n + 1) rfl
    · simpa using π₂ ≫= ha
    · simpa using hb

end MapShortComplex

end CochainComplex.mappingCone

namespace CochainComplex

open HomologicalComplex

variable {C : Type*} [Category* C] [Abelian C]

/-- The mapping cone of $`\varphi : K \longrightarrow L` is exact at degree {lean}`n` if and only if
{lean}`φ` induces an epimorphism on $`H^n` and a monomorphism on $`H^{n+1}`. -/
theorem exactAt_mappingCone_iff {K L : CochainComplex C ℤ} (φ : K ⟶ L) (n : ℤ) :
    (mappingCone φ).ExactAt n ↔
      Epi (HomologicalComplex.homologyMap φ n) ∧
        Mono (HomologicalComplex.homologyMap φ (n + 1)) := by
  let F := HomotopyCategory.homologyFunctor C (ComplexShape.up ℤ) 0
  let T := mappingCone.triangleh φ
  have hT := HomotopyCategory.mappingCone_triangleh_distinguished φ
  have hzero_iff : IsZero ((F.shift n).obj T.obj₃) ↔
      Epi ((F.shift n).map T.mor₁) ∧ Mono ((F.shift (n + 1)).map T.mor₁) := by
    rw [(F.homologySequence_exact₃ _ hT n (n + 1) rfl).isZero_X₂_iff,
      F.homologySequence_epi_shift_map_mor₁_iff _ hT n,
      F.homologySequence_mono_shift_map_mor₁_iff _ hT n (n + 1) rfl, and_comm]
  have hnat (k : ℤ) := HomotopyCategory.homologyFunctorFactors C (ComplexShape.up ℤ) k
  have hzero : IsZero ((F.shift n).obj T.obj₃) ↔ (mappingCone φ).ExactAt n := by
    rw [HomologicalComplex.exactAt_iff_isZero_homology, HomotopyCategory.shift_homologyFunctor]
    exact ((hnat n).app (mappingCone φ)).isZero_iff
  have hepi : Epi ((F.shift n).map T.mor₁) ↔ Epi (HomologicalComplex.homologyMap φ n) := by
    rw [HomotopyCategory.shift_homologyFunctor]
    exact (MorphismProperty.epimorphisms C).arrow_mk_iso_iff
      (Arrow.isoOfNatIso (hnat n) (Arrow.mk φ))
  have hmono :
      Mono ((F.shift (n + 1)).map T.mor₁) ↔ Mono (HomologicalComplex.homologyMap φ (n + 1)) := by
    rw [HomotopyCategory.shift_homologyFunctor]
    exact (MorphismProperty.monomorphisms C).arrow_mk_iso_iff
      (Arrow.isoOfNatIso (hnat (n + 1)) (Arrow.mk φ))
  rw [← hzero, hzero_iff, hepi, hmono]

/-- The mapping cone of $`\varphi : K \longrightarrow L` is exact in degree {lean}`i` if {lean}`L`
is exact in degree {lean}`i` and {lean}`K` is exact in degree $`j = i + 1`. -/
theorem exactAt_mappingCone {K L : CochainComplex C ℤ} (φ : K ⟶ L) {i j : ℤ} (hij : i + 1 = j)
    (hL : L.ExactAt i) (hK : K.ExactAt j) : (mappingCone φ).ExactAt i :=
  (shortExact_of_degreewise_shortExact (mappingCone.triangleRotateShortComplex φ)
    fun n ↦ (mappingCone.triangleRotateShortComplexSplitting φ n).shortExact).exactAt_X₂ i hL
    ((K.exactAt_shift_iff 1 i j (by omega)).2 hK)

end CochainComplex

namespace CategoryTheory.NatTrans

open CochainComplex

variable {C : Type*} [Category* C] {D : Type*} [Category* D]

section Preadditive

variable [Preadditive C] [HasBinaryBiproducts C] {F G : D ⥤ CochainComplex C ℤ} (τ : F ⟶ G)

/-- For a natural transformation $`\tau : F \longrightarrow G` of functors with values in cochain
complexes, the sequence $`G \longrightarrow \operatorname{cone}(\tau) \longrightarrow F[1]` of
functors: objectwise, the rotation {name}`CochainComplex.mappingCone.triangleRotateShortComplex` of
the mapping cone triangle, that is, the inclusion of {lean}`G` in the mapping cone followed by the
projection onto the shift of {lean}`F`. -/
@[expose, simps]
noncomputable def mappingConeInrShortComplex : ShortComplex (D ⥤ CochainComplex C ℤ) where
  X₁ := G
  X₂ := mappingConeFunctor τ
  X₃ := F ⋙ shiftFunctor _ (1 : ℤ)
  f :=
    { app X := mappingCone.inr (τ.app X)
      naturality X X' f :=
        ((mappingCone.triangleMap (τ.app X) (τ.app X') (F.map f) (G.map f)
          (τ.naturality f).symm).comm₂).symm }
  g :=
    { app X := (mappingCone.triangle (τ.app X)).mor₃
      naturality X X' f :=
        ((mappingCone.triangleMap (τ.app X) (τ.app X') (F.map f) (G.map f)
          (τ.naturality f).symm).comm₃).symm }
  zero := by
    ext X : 2
    exact (mappingCone.triangleRotateShortComplex (τ.app X)).zero

end Preadditive

variable [Abelian C] {F G : D ⥤ CochainComplex C ℤ} (τ : F ⟶ G)

/-- For a natural transformation $`\tau : F \longrightarrow G` of functors with values in cochain
complexes, the sequence $`G \longrightarrow \operatorname{cone}(\tau) \longrightarrow F[1]` of
functors is short exact: objectwise it is the degreewise split sequence
{name}`CochainComplex.mappingCone.triangleRotateShortComplex`. -/
lemma shortExact_mappingConeInrShortComplex : (mappingConeInrShortComplex τ).ShortExact :=
  ShortComplex.shortExact_of_forall_evaluation _ fun X ↦
    HomologicalComplex.shortExact_of_degreewise_shortExact
      (mappingCone.triangleRotateShortComplex (τ.app X)) fun n ↦
        (mappingCone.triangleRotateShortComplexSplitting (τ.app X) n).shortExact

end CategoryTheory.NatTrans
