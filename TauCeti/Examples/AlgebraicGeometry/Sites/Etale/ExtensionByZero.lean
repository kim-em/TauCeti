/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Sites.Etale.Constructible.ExtensionByZero
import scripts.DocRoles

set_option doc.verso true

/-!
# Extension by zero from $`\mathbb{G}_m` to $`\mathbb{A}^1`

Let $`k` be a field and $`j : \mathbb{G}_m \longrightarrow \mathbb{A}^1` the inclusion,
$`\operatorname{Spec} k[X, X^{-1}] \longrightarrow \operatorname{Spec} k[X]`. For a ring $`\Lambda`,
the extension by zero $`j_! \Lambda` of the constant sheaf $`\Lambda` is constructible
({forward}`TauCeti.Examples.ExtensionByZeroAffineLine.constructibleSheaf_extensionByZero`), its
stalks at geometric points over the origin vanish
({forward (full := TauCeti.Examples.ExtensionByZeroAffineLine.isZero_etaleStalk_extensionByZero_of_origin)}`isZero_etaleStalk_extensionByZero_of_origin`)
and its stalks at geometric points of $`\mathbb{G}_m` are $`\Lambda`
({forward (full := TauCeti.Examples.ExtensionByZeroAffineLine.etaleStalkExtensionByZeroIso)}`etaleStalkExtensionByZeroIso`).
For $`\Lambda \ne 0` it is not locally constant, whatever the allowed values
({forward (full := TauCeti.Examples.ExtensionByZeroAffineLine.not_isLocallyConstantIn_extensionByZero)}`not_isLocallyConstantIn_extensionByZero`):
the origin lies in the closure of $`\mathbb{G}_m`.
-/

public section

universe u

open CategoryTheory Limits AlgebraicGeometry Scheme Polynomial

namespace TauCeti.Examples.ExtensionByZeroAffineLine

open TauCeti.AlgebraicGeometry.Scheme

variable (k : Type u) [Field k] (Λ : Type u) [Ring Λ]

/-- The inclusion $`\mathbb{G}_m \longrightarrow \mathbb{A}^1` over {lean}`k`, as
$`\operatorname{Spec} k[X, X^{-1}] \longrightarrow \operatorname{Spec} k[X]`. -/
noncomputable abbrev j : Spec (.of (Localization.Away (X : k[X]))) ⟶ Spec (.of k[X]) :=
  Spec.map (CommRingCat.ofHom (algebraMap k[X] (Localization.Away (X : k[X]))))

/-- The origin of $`\mathbb{A}^1`, the prime ideal $`(X)` of $`k[X]`. -/
noncomputable def origin : Spec (.of k[X]) :=
  ⟨Ideal.span {X}, (Ideal.span_singleton_prime X_ne_zero).mpr prime_X⟩

/-- The extension by zero $`j_! \Lambda` of the constant sheaf {lean}`Λ` on $`\mathbb{G}_m`. -/
noncomputable abbrev extensionByZero : Sheaf (smallEtaleTopology (Spec (.of k[X])))
    (ModuleCat.{u} Λ) :=
  ((j k).smallEtaleExtensionByZero (ModuleCat.{u} Λ)).obj
    ((constantSheaf (smallEtaleTopology _) (ModuleCat.{u} Λ)).obj (.of Λ Λ))

/-- The image of $`\mathbb{G}_m` in $`\mathbb{A}^1` is the basic open $`D(X)`. -/
lemma range_j : Set.range (j k) = (PrimeSpectrum.basicOpen (X : k[X]) : Set (PrimeSpectrum k[X])) :=
  PrimeSpectrum.localization_away_comap_range _ _

lemma origin_notMem_range_j : origin k ∉ Set.range (j k) := by
  rw [range_j]
  exact fun h ↦ h (Ideal.subset_span rfl)

/-- The origin lies in the closure of $`\mathbb{G}_m`, which is dense in the irreducible
$`\mathbb{A}^1`. -/
lemma origin_mem_closure_range_j : origin k ∈ closure (Set.range (j k)) := by
  rw [range_j]
  refine ((PrimeSpectrum.basicOpen (X : k[X])).isOpen.dense ?_).closure_eq ▸ Set.mem_univ _
  exact ⟨⟨⊥, Ideal.isPrime_bot⟩, fun h ↦ X_ne_zero ((Submodule.mem_bot _).mp h)⟩

/-- $`j_! \Lambda` is constructible, through the stratification $`\mathbb{G}_m \sqcup \{0\}`. -/
theorem constructibleSheaf_extensionByZero :
    (Spec (.of k[X])).constructibleSheaf Λ (extensionByZero k Λ) :=
  (j k).constructibleSheaf_smallEtaleExtensionByZero (constructibleSheaf_constantSheaf _)

/-- The stalk of $`j_! \Lambda` at a geometric point over the origin is zero. -/
theorem isZero_etaleStalk_extensionByZero_of_origin {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (s : Spec (.of Ω) ⟶ Spec (.of k[X])) (hs : ∀ z, s z = origin k) :
    IsZero ((etaleStalk Λ s).obj (extensionByZero k Λ)) :=
  (j k).isZero_sheafFiber_smallEtaleExtensionByZero_obj_of_notMem_range _
    ((hs default).symm ▸ origin_notMem_range_j k) _

/-- The stalk of $`j_! \Lambda` at a geometric point of $`\mathbb{G}_m` is {lean}`Λ`. -/
noncomputable def etaleStalkExtensionByZeroIso {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (t : Spec (.of Ω) ⟶ Spec (.of (Localization.Away (X : k[X])))) :
    (etaleStalk Λ (t ≫ j k)).obj (extensionByZero k Λ) ≅ .of Λ Λ :=
  ((j k).smallEtaleExtensionByZeroCompSheafFiberIso (ModuleCat.{u} Λ) t).app _ ≪≫
    (pointSmallEtale t).sheafFiberConstantSheafIso _

/-- For $`\Lambda \ne 0`, $`j_! \Lambda` is not locally constant, with values in any property
{lean}`P` of modules. -/
theorem not_isLocallyConstantIn_extensionByZero [Nontrivial Λ] (P : ObjectProperty (ModuleCat Λ)) :
    ¬ (extensionByZero k Λ).IsLocallyConstantIn (smallEtaleTopology _) P :=
  haveI : Nontrivial (ModuleCat.of Λ Λ) := inferInstanceAs (Nontrivial Λ)
  (j k).not_isLocallyConstantIn_smallEtaleExtensionByZero_constantSheaf
    (origin_mem_closure_range_j k) (origin_notMem_range_j k) _ P

end TauCeti.Examples.ExtensionByZeroAffineLine
