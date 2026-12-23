/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FormalScheme.Morphism
public import TauCeti.RingTheory.AdicRing.CompletedTensorProduct
import scripts.DocRoles

set_option doc.verso true

/-!
# Fibre products of affine formal schemes

Let $`A`, $`B` and $`C` be adic rings of finite ideal type, with $`B` and $`C` algebras over $`A`
whose structure maps $`A \to B` and $`A \to C` are continuous. The formal spectrum of the completed
tensor product $`B \widehat{\otimes}_A C` ({name}`TauCeti.AdicRing.CompletedTensorProduct` of $`A`,
$`B` and $`C`), with the morphisms induced by $`b \mapsto b \otimes 1` and $`c \mapsto 1 \otimes c`,
is the fibre product $`\operatorname{Spf} B \times_{\operatorname{Spf} A} \operatorname{Spf} C` in
the category of formal schemes (EGA I, Ch. I, 10.7.2 and 10.7.3). The structure maps need not be
adic, as for $`\mathbb{Z}_p \to \mathbb{Z}_p[[S]]` with the $`(p, S)`-adic topology on
$`\mathbb{Z}_p[[S]]`.

The proof combines two universal properties. A morphism from a formal scheme $`T` to
$`\operatorname{Spf} R` is a ring homomorphism $`R \to \Gamma(T, \mathcal{O}_T)` that is continuous
on the affine formal opens of $`T` ({name}`TauCeti.FormalScheme.homSpfEquiv`), that is, continuous
for the canonical topology {name}`TauCeti.FormalScheme.openSectionsTopology` of $`T` at $`\top`. For
this topology $`\Gamma(T, \mathcal{O}_T)` is a complete Hausdorff linearly topologised ring, so the
universal property of the completed tensor product
({name}`TauCeti.AdicRing.CompletedTensorProduct.lift`) applies to it.

The isomorphism {forward}`TauCeti.FormalScheme.Spf.tensorPullbackIso` and its compatibility with the
projections follow Mathlib's
{name (scope := "Mathlib.AlgebraicGeometry.Pullbacks")}`AlgebraicGeometry.pullbackSpecIso` for
affine schemes.

## Main results

* {forward}`TauCeti.FormalScheme.Spf.isPullback_completedTensorProduct`: the square formed by
  $`\operatorname{Spf}(B \widehat{\otimes}_A C)`, $`\operatorname{Spf} B`, $`\operatorname{Spf} C`
  and $`\operatorname{Spf} A` is a pullback square of formal schemes.
* {forward}`TauCeti.FormalScheme.Spf.tensorPullbackIso`: the isomorphism
  $`\operatorname{Spf} B \times_{\operatorname{Spf} A} \operatorname{Spf} C \cong \operatorname{Spf}(B \widehat{\otimes}_A C)`.

## References

* A. Grothendieck and J. Dieudonné, _Éléments de géométrie algébrique I_, Ch. 0, 7.7.1, and
  Ch. I, 10.7.2–10.7.3.
-/

public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open TauCeti.AdicRing TauCeti.AdicRing.CompletedTensorProduct

universe u

namespace TauCeti.FormalScheme.Spf

variable (A B C : Type u) [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsAdicRing A]
  [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] [IsAdicRing B] [Algebra A B]
  [CommRing C] [TopologicalSpace C] [IsTopologicalRing C] [IsAdicRing C] [Algebra A C]

section Lift

variable {A B C} {T : FormalScheme.{u}} {φ₁ : B →+* T.presheaf.obj (op ⊤)}
  {φ₂ : C →+* T.presheaf.obj (op ⊤)}

omit [TopologicalSpace A] [IsTopologicalRing A] [IsAdicRing A] in
/-- Ring homomorphisms $`\varphi_1 : B \to \Gamma(T, \mathcal{O}_T)` and
$`\varphi_2 : C \to \Gamma(T, \mathcal{O}_T)` that are continuous on affine formal opens and agree
on {lean}`A` extend uniquely to a ring homomorphism
$`B \widehat{\otimes}_A C \to \Gamma(T, \mathcal{O}_T)` continuous on affine formal opens. This is
{name}`CompletedTensorProduct.lift` for the canonical topology {lean}`T.openSectionsTopology ⊤`, for
which $`\Gamma(T, \mathcal{O}_T)` is complete, Hausdorff and linearly topologised. -/
private theorem existsUnique_sectionsLift (h₁ : ContinuousOnAffines T B φ₁)
    (h₂ : ContinuousOnAffines T C φ₂) (h : φ₁.comp (algebraMap A B) = φ₂.comp (algebraMap A C)) :
    ∃! ψ : CompletedTensorProduct A B C →+* T.presheaf.obj (op ⊤), ContinuousOnAffines T _ ψ ∧
      ψ.comp (inl A B C : B →+* CompletedTensorProduct A B C) = φ₁ ∧
        ψ.comp (inr A B C : C →+* CompletedTensorProduct A B C) = φ₂ := by
  let _ : TopologicalSpace (T.presheaf.obj (op ⊤)) := T.openSectionsTopology ⊤
  have := T.openSectionsTopology_isTopologicalRing ⊤
  let _ : UniformSpace (T.presheaf.obj (op ⊤)) := IsTopologicalAddGroup.rightUniformSpace _
  have : IsUniformAddGroup (T.presheaf.obj (op ⊤)) := isUniformAddGroup_of_addCommGroup
  have := T.openSectionsTopology_isLinearTopology ⊤
  have := T.openSectionsTopology_t2Space ⊤
  have := T.openSectionsTopology_completeSpace ⊤ rfl
  -- `Γ(T, 𝒪_T)` is an `A`-algebra through `B`; `φ₂` is then an `A`-algebra map by `h`
  let _ : Algebra A (T.presheaf.obj (op ⊤)) := (φ₁.comp (algebraMap A B)).toAlgebra
  let ψ := lift
    (⟨{ φ₁ with commutes' := fun _ ↦ rfl }, (continuousOnAffines_iff_continuous T B φ₁).mp h₁⟩,
      ⟨{ φ₂ with commutes' := fun a ↦ congr($h a).symm },
        (continuousOnAffines_iff_continuous T C φ₂).mp h₂⟩)
  have hl : (ψ : CompletedTensorProduct A B C →+* T.presheaf.obj (op ⊤)).comp
      (inl A B C : B →+* CompletedTensorProduct A B C) = φ₁ :=
    RingHom.ext fun b ↦ lift_inl _ b
  have hr : (ψ : CompletedTensorProduct A B C →+* T.presheaf.obj (op ⊤)).comp
      (inr A B C : C →+* CompletedTensorProduct A B C) = φ₂ :=
    RingHom.ext fun c ↦ lift_inr _ c
  refine ⟨ψ, ⟨(continuousOnAffines_iff_continuous _ _ _).mpr ψ.continuous, hl, hr⟩,
    fun ψ' ⟨hψ', hl', hr'⟩ ↦ ringHom_ext ((continuousOnAffines_iff_continuous _ _ _).mp hψ')
      ψ.continuous (hl'.trans hl.symm) (hr'.trans hr.symm)⟩

end Lift

variable {A B C} (hB : Continuous (algebraMap A B)) (hC : Continuous (algebraMap A C))

/-- The two composites $`\operatorname{Spf}(B \widehat{\otimes}_A C) \to \operatorname{Spf} A`
through {lean}`Spf B` and through {lean}`Spf C` agree. -/
private theorem ofSpfMap_inl_comp_eq :
    ofSpfMap (inl A B C : B →+* CompletedTensorProduct A B C) (continuous_inl A B C) ≫
        ofSpfMap (algebraMap A B) hB =
      ofSpfMap (inr A B C : C →+* CompletedTensorProduct A B C) (continuous_inr A B C) ≫
        ofSpfMap (algebraMap A C) hC := by
  refine (ofSpfMap_comp _ (continuous_inl A B C) _ hB).symm.trans
    (Eq.trans ?_ (ofSpfMap_comp _ (continuous_inr A B C) _ hC))
  congr 1
  exact (inl A B C).comp_algebraMap.trans (inr A B C).comp_algebraMap.symm

variable (A B C) in
/-- *Fibre products of affine formal schemes* (EGA I, Ch. I, 10.7.3): the formal spectrum of the
completed tensor product $`B \widehat{\otimes}_A C`, with the morphisms induced by
$`b \mapsto b \otimes 1` and $`c \mapsto 1 \otimes c`, is the fibre product of
$`\operatorname{Spf} B \to \operatorname{Spf} A \leftarrow \operatorname{Spf} C` in the category of
formal schemes. -/
theorem isPullback_completedTensorProduct :
    IsPullback (ofSpfMap (inl A B C : B →+* CompletedTensorProduct A B C) (continuous_inl A B C))
      (ofSpfMap (inr A B C : C →+* CompletedTensorProduct A B C) (continuous_inr A B C))
      (ofSpfMap (algebraMap A B) hB) (ofSpfMap (algebraMap A C) hC) := by
  have hs (s : PullbackCone (ofSpfMap (algebraMap A B) hB) (ofSpfMap (algebraMap A C) hC)) :
      (FormalScheme.sectionsHom s.fst).comp (algebraMap A B) =
        (FormalScheme.sectionsHom s.snd).comp (algebraMap A C) := by
    rw [← sectionsHom_comp_ofSpfMap _ _ hB, ← sectionsHom_comp_ofSpfMap _ _ hC, s.condition]
  let ψ (s : PullbackCone (ofSpfMap (algebraMap A B) hB) (ofSpfMap (algebraMap A C) hC)) :=
    existsUnique_sectionsLift (continuousOnAffines_sectionsHom s.fst)
      (continuousOnAffines_sectionsHom s.snd) (hs s)
  refine .of_isLimit (PullbackCone.IsLimit.mk (ofSpfMap_inl_comp_eq hB hC)
    (fun s ↦ homOfContinuousOnAffines _ (ψ s).exists.choose_spec.1)
    (fun s ↦ FormalScheme.sectionsHom_injective ?_) (fun s ↦ FormalScheme.sectionsHom_injective ?_)
    fun s m hl hr ↦ FormalScheme.sectionsHom_injective ?_)
  · refine (sectionsHom_comp_ofSpfMap _ _ _).trans ?_
    rw [sectionsHom_homOfContinuousOnAffines]
    exact (ψ s).exists.choose_spec.2.1
  · refine (sectionsHom_comp_ofSpfMap _ _ _).trans ?_
    rw [sectionsHom_homOfContinuousOnAffines]
    exact (ψ s).exists.choose_spec.2.2
  · rw [sectionsHom_homOfContinuousOnAffines]
    exact (ψ s).unique ⟨continuousOnAffines_sectionsHom m,
      (sectionsHom_comp_ofSpfMap m _ _).symm.trans congr(FormalScheme.sectionsHom $hl),
      (sectionsHom_comp_ofSpfMap m _ _).symm.trans congr(FormalScheme.sectionsHom $hr)⟩
      (ψ s).exists.choose_spec

instance hasPullback_ofSpfMap :
    HasPullback (ofSpfMap (algebraMap A B) hB) (ofSpfMap (algebraMap A C) hC) :=
  (isPullback_completedTensorProduct A B C hB hC).hasPullback

/-- The fibre product $`\operatorname{Spf} B \times_{\operatorname{Spf} A} \operatorname{Spf} C` of
affine formal schemes is the formal spectrum of the completed tensor product
$`B \widehat{\otimes}_A C` (EGA I, Ch. I, 10.7.3). -/
noncomputable def tensorPullbackIso :
    pullback (ofSpfMap (algebraMap A B) hB) (ofSpfMap (algebraMap A C) hC) ≅
      ofSpf (CompletedTensorProduct A B C) :=
  (isPullback_completedTensorProduct A B C hB hC).isoPullback.symm

/-- Under {name}`tensorPullbackIso`, the first projection is induced by $`b \mapsto b \otimes 1`. -/
@[reassoc (attr := simp)]
theorem tensorPullbackIso_inv_fst :
    (tensorPullbackIso hB hC).inv ≫ pullback.fst _ _ =
      ofSpfMap (inl A B C : B →+* CompletedTensorProduct A B C) (continuous_inl A B C) :=
  (isPullback_completedTensorProduct A B C hB hC).isoPullback_hom_fst

/-- Under {name}`tensorPullbackIso`, the second projection is induced by $`c \mapsto 1 \otimes c`.
-/
@[reassoc (attr := simp)]
theorem tensorPullbackIso_inv_snd :
    (tensorPullbackIso hB hC).inv ≫ pullback.snd _ _ =
      ofSpfMap (inr A B C : C →+* CompletedTensorProduct A B C) (continuous_inr A B C) :=
  (isPullback_completedTensorProduct A B C hB hC).isoPullback_hom_snd

/-- The first projection of
$`\operatorname{Spf} B \times_{\operatorname{Spf} A} \operatorname{Spf} C` is induced by
$`b \mapsto b \otimes 1` through {name}`tensorPullbackIso`. -/
@[reassoc (attr := simp)]
theorem tensorPullbackIso_hom_fst :
    (tensorPullbackIso hB hC).hom ≫
      ofSpfMap (inl A B C : B →+* CompletedTensorProduct A B C) (continuous_inl A B C) =
        pullback.fst _ _ :=
  (isPullback_completedTensorProduct A B C hB hC).isoPullback_inv_fst

/-- The second projection of
$`\operatorname{Spf} B \times_{\operatorname{Spf} A} \operatorname{Spf} C` is induced by
$`c \mapsto 1 \otimes c` through {name}`tensorPullbackIso`. -/
@[reassoc (attr := simp)]
theorem tensorPullbackIso_hom_snd :
    (tensorPullbackIso hB hC).hom ≫
      ofSpfMap (inr A B C : C →+* CompletedTensorProduct A B C) (continuous_inr A B C) =
        pullback.snd _ _ :=
  (isPullback_completedTensorProduct A B C hB hC).isoPullback_inv_snd

end TauCeti.FormalScheme.Spf
