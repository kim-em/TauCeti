/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
public import TauCeti.Algebra.Category.FGModuleCat.Generator.Basic
public import TauCeti.Algebra.Module.Generator
import TauCeti.Algebra.Module.Generator.Injective
public import TauCeti.RingTheory.DominantDimension.Basic
import Mathlib.RingTheory.HopkinsLevitzki
import TauCeti.Algebra.Category.FGModuleCat.Generator.Endomorphism
import TauCeti.Algebra.Category.ModuleCat.Ext.Basic
import TauCeti.Algebra.Category.ModuleCat.Ext.DominantDimension
import TauCeti.Algebra.Category.ModuleCat.Ext.Extension
import TauCeti.Algebra.Category.ModuleCat.Quotient
import TauCeti.Algebra.Homology.Ext.Presentation
import TauCeti.Algebra.Homology.ShortComplex.ModuleCat
import TauCeti.LinearAlgebra.Exact
import TauCeti.RingTheory.Artinian.End
import scripts.DocRoles

set_option doc.verso true

/-!
# Müller's theorem: dominant dimension of an endomorphism ring and self-extensions

Let $`A` be an Artin algebra and $`M` a generator-cogenerator of $`\operatorname{mod}(A)`, with
endomorphism ring $`\Gamma = \operatorname{End}_A(M)` acting on $`M` by evaluation. By the
Morita-Tachikawa correspondence $`\Gamma` has dominant dimension at least two. *Müller's theorem*
measures how much larger it is: for every $`n`, $`\operatorname{dom.dim} \Gamma \ge n + 2`
exactly when $`\operatorname{Ext}^i_A(M, M) = 0` for $`1 \le i \le n`
({forward}`TauCeti.natCast_add_two_le_dominantDimension_end_iff`).

Since $`\Gamma` acts on $`M` on the left, the left $`\Gamma`-modules coming from
$`\operatorname{mod}(A)` are the modules $`\operatorname{Hom}_A(Y, M)`, and the regular module is
$`\operatorname{Hom}_A(M, M)`. The theorem is proved for all of them at once
({forward}`TauCeti.natCast_add_two_le_dominantDimension_linearMap_iff`): for a finitely generated
$`A`-module $`Y`, the $`\Gamma`-module $`\operatorname{Hom}_A(Y, M)` has dominant dimension at least
$`n + 2` exactly when $`\operatorname{Ext}^i_A(Y, M) = 0` for $`1 \le i \le n`. The case $`n = 0`
always holds ({name}`TauCeti.two_le_dominantDimension_linearMap_of_projective_of_injective`). For
the inductive step take $`0 \to K \to A^k \to Y \to 0`, which gives the exact sequence
$`0 \to \operatorname{Hom}_A(Y, M) \to M^k \to \operatorname{Hom}_A(K, M) \to \operatorname{Ext}^1_A(Y, M) \to 0`
of $`\Gamma`-modules with $`M^k` projective-injective. Write $`C` for the image of
$`M^k \to \operatorname{Hom}_A(K, M)`. Then
$`\operatorname{dom.dim} \operatorname{Hom}_A(Y, M) \ge n + 3` exactly when
$`\operatorname{dom.dim} C \ge n + 2`
({name}`ModuleCat.natCast_add_one_le_dominantDimension_iff_of_shortExact`). If
$`\operatorname{Ext}^1_A(Y, M) = 0`, then $`C = \operatorname{Hom}_A(K, M)` and
$`\operatorname{Ext}^{i+1}_A(Y, M) \cong \operatorname{Ext}^i_A(K, M)`, so induction applies to
$`K`.

Conversely, suppose $`\operatorname{dom.dim} C \ge 2`; it remains to show that
$`E = \operatorname{Hom}_A(K, M) / C`,
which is $`\operatorname{Ext}^1_A(Y, M)`, vanishes. Since $`M` is injective over $`\Gamma` and
$`A \cong \operatorname{End}_{\Gamma}(M)` by the double centralizer property of a generator, every
$`\Gamma`-linear map $`\operatorname{Hom}_A(K, M) \to M` is evaluation at an element of $`K`
({name}`TauCeti.Module.IsGenerator.exists_forall_eq_apply`). Such a map vanishing on $`C` is
evaluation at an element of $`K` killed by every map $`A^k \to M`, hence at zero, as $`M` is
faithful. So $`E` has no nonzero $`\Gamma`-linear maps to $`M`, nor to $`\Gamma`. The Ext criterion
for dominant dimension then gives $`\operatorname{Ext}^1_{\Gamma}(E, C) = 0`, so $`E` is a direct
summand of $`\operatorname{Hom}_A(K, M)`. Evaluations at elements of $`K` separate the points of
$`\operatorname{Hom}_A(K, M)`, so $`E = 0`.

## Main results

* {forward}`TauCeti.natCast_add_two_le_dominantDimension_linearMap_iff`: *Müller's theorem for the
  modules $`\operatorname{Hom}_A(Y, M)`*.
* {forward}`TauCeti.natCast_add_two_le_dominantDimension_end_iff_of_injective`: *Müller's theorem*
  for a generator over a left Noetherian ring that is injective over its Artinian endomorphism ring.
* {forward}`TauCeti.natCast_add_two_le_dominantDimension_end_iff`: *Müller's theorem* for a
  generator-cogenerator of $`\operatorname{mod}(A)`, for an Artin algebra $`A`.

## References

* B. J. Müller, _The classification of algebras by dominant dimension_, Canad. J. Math. 20 (1968),
  398–409, Lemma 3, pp. 401–402.
-/

public section

open CategoryTheory CategoryTheory.Abelian

universe u v w

namespace TauCeti

variable {A : Type u} [Ring A] {M : Type u} [AddCommGroup M] [Module A M]

/-- If the image $`C` of the restriction
$`\operatorname{Hom}_A(A^k, M) \to \operatorname{Hom}_A(K, M)` along an injective map
$`\iota : K \to A^k` has dominant dimension at least two over $`\Gamma`, then the restriction is
surjective. -/
private theorem surjective_lcomp_of_two_le_dominantDimension [Module.IsGenerator A M]
    [Module.Injective (Module.End A M) M] {K : Type u} [AddCommGroup K] [Module A K]
    [Module.Finite A K] {k : ℕ} (ι : K →ₗ[A] Fin k → A) (hι : Function.Injective ι)
    (h : 2 ≤ CategoryTheory.dominantDimension (ModuleCat.of (Module.End A M)
      (LinearMap.range (LinearMap.lcomp (Module.End A M) M ι)))) :
    Function.Surjective (LinearMap.lcomp (Module.End A M) M ι) := by
  set r := LinearMap.lcomp (Module.End A M) M ι
  -- Restrictions of maps `Aᵏ → M` vanish in `E = Hom_A(K, M) / C`.
  have hker (φ : (Fin k → A) →ₗ[A] M) : (LinearMap.range r).mkQ (r φ) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).2 (LinearMap.mem_range_self r φ)
  -- A `Γ`-linear map from `E = Hom_A(K, M) / C` to `M` is evaluation at an element of `K` killed
  -- by every map `Aᵏ → M`, hence at zero.
  have hM (g : ((K →ₗ[A] M) ⧸ LinearMap.range r) →ₗ[Module.End A M] M) : g = 0 := by
    obtain ⟨z, hz⟩ := Module.IsGenerator.exists_forall_eq_apply (g ∘ₗ (LinearMap.range r).mkQ)
    have hz0 : z = 0 := hι <| by
      rw [map_zero]
      funext j
      refine eq_of_smul_eq_smul (α := M) fun m ↦ ?_
      -- Evaluate at `z` the restriction of `x ↦ x j • m`.
      simpa [r, hker] using (hz (r ((LinearMap.proj j : (Fin k → A) →ₗ[A] A).smulRight m))).symm
    refine Submodule.linearMap_qext _ (LinearMap.ext fun f ↦ ?_)
    simpa [hz0] using hz f
  -- Hence `E` has zero dual, through the evaluations `Γ → M`.
  have hdual : Subsingleton (((K →ₗ[A] M) ⧸ LinearMap.range r) →ₗ[Module.End A M]
      Module.End A M) := by
    refine subsingleton_of_forall_eq 0 fun g ↦ LinearMap.ext fun x ↦ LinearMap.ext fun m ↦ ?_
    simpa using LinearMap.congr_fun (hM (LinearMap.applyₗ' (Module.End A M) m ∘ₗ g)) x
  -- `Ext¹_Γ(E, C) = 0`, so `0 → C → Hom_A(K, M) → E → 0` splits.
  let S := (LinearMap.range r).quotientShortComplex
  let E := S.X₃
  have hS := (LinearMap.range r).shortExact_quotientShortComplex
  have hExt : Subsingleton (Ext E S.X₁ 1) :=
    ModuleCat.subsingleton_ext_of_natCast_le_dominantDimension S.X₁ (n := 2) h E hdual 1
      (by norm_num)
  obtain ⟨s, hs⟩ := (hS.mk₀_comp_extClass_eq_zero_iff (𝟙 E)).1 (hExt.elim _ _)
  -- The splitting `E → Hom_A(K, M)` is zero, since evaluations separate points.
  have hE (y : E) : y = 0 := by
    have hy : s.hom y = 0 := LinearMap.ext fun z ↦
      LinearMap.congr_fun (hM (LinearMap.applyₗ' (Module.End A M) z ∘ₗ s.hom)) y
    have h' := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hs) y
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_id, LinearMap.id_apply,
      hy, map_zero] at h'
    exact h'.symm
  exact LinearMap.range_eq_top.1 (Submodule.Quotient.subsingleton_iff.1
    ⟨fun a b ↦ (hE a).trans (hE b).symm⟩)

/-- For a surjection $`p : A^k \to Y`, the $`\Gamma`-module $`\operatorname{Hom}_A(Y, M)` has
dominant dimension at least $`n + 3` exactly when the image of the restriction
$`\operatorname{Hom}_A(A^k, M) \to \operatorname{Hom}_A(\ker p, M)` has dominant dimension at least
$`n + 2`: the sequence $`0 \to \operatorname{Hom}_A(Y, M) \to M^k \to \operatorname{image} \to 0` is
short exact with $`M^k` projective-injective. -/
private theorem natCast_add_three_le_dominantDimension_linearMap_iff
    [Module.IsGenerator A M] [Module.Injective (Module.End A M) M]
    [IsArtinianRing (Module.End A M)] (hΓ : 1 ≤ dominantDimension (Module.End A M))
    {Y : Type u} [AddCommGroup Y] [Module A Y] {k : ℕ} (p : (Fin k → A) →ₗ[A] Y)
    (hp : Function.Surjective p) (n : ℕ) :
    ((n + 3 : ℕ) : ℕ∞) ≤
        CategoryTheory.dominantDimension (ModuleCat.of (Module.End A M) (Y →ₗ[A] M)) ↔
      ((n + 2 : ℕ) : ℕ∞) ≤ CategoryTheory.dominantDimension (ModuleCat.of (Module.End A M)
        (LinearMap.range (LinearMap.lcomp (Module.End A M) M (LinearMap.ker p).subtype))) := by
  let r := LinearMap.lcomp (Module.End A M) M (LinearMap.ker p).subtype
  have hex := (LinearMap.exact_subtype_ker_map p).lcomp_of_surjective (T := Module.End A M) M hp
  let S := ModuleCat.shortComplexOfCompEqZero (LinearMap.lcomp (Module.End A M) M p)
    r.rangeRestrict (LinearMap.ext fun f ↦ Subtype.ext (hex.apply_apply_eq_zero f))
  have hS : S.ShortExact := ModuleCat.shortComplex_shortExact S
    (LinearMap.exact_iff.2 ((LinearMap.ker_rangeRestrict r).trans (LinearMap.exact_iff.1 hex)))
    (LinearMap.lcomp_injective_of_surjective p hp) r.surjective_rangeRestrict
  -- `Hom_A(Aᵏ, M) ≅ Mᵏ` is finitely generated, projective and injective over `Γ`.
  let e := LinearEquiv.piRing A M (Fin k) (Module.End A M)
  have : Projective S.X₂ :=
    Projective.of_iso e.toModuleIso.symm ((IsProjective.iff_projective _).1 inferInstance)
  have : Injective S.X₂ :=
    Injective.of_iso e.toModuleIso.symm (Module.injective_object_of_injective_module _ _)
  have : Module.Finite (Module.End A M) S.X₂ := Module.Finite.equiv e.symm
  exact ModuleCat.natCast_add_one_le_dominantDimension_iff_of_shortExact hΓ hS (n + 2)

/-- *Müller's theorem for the modules $`\operatorname{Hom}_A(Y, M)`.* Let {lean}`A` be left
Noetherian and {lean}`M` a finitely generated generator over {lean}`A` that is injective over its
endomorphism ring $`\Gamma`, and suppose that $`\Gamma` is Artinian. For a finitely generated
{lean}`A`-module {lean}`Y`, the $`\Gamma`-module $`\operatorname{Hom}_A(Y, M)` has dominant
dimension at least $`n + 2` exactly when $`\operatorname{Ext}^i_A(Y, M) = 0` for $`1 \le i \le n`.
-/
theorem natCast_add_two_le_dominantDimension_linearMap_iff [IsNoetherianRing A]
    [Module.Finite A M] [Module.IsGenerator A M] [Module.Injective (Module.End A M) M]
    [IsArtinianRing (Module.End A M)] (n : ℕ) (Y : Type u) [AddCommGroup Y] [Module A Y]
    [Module.Finite A Y] :
    ((n + 2 : ℕ) : ℕ∞) ≤
        CategoryTheory.dominantDimension (ModuleCat.of (Module.End A M) (Y →ₗ[A] M)) ↔
      ∀ i < n, Subsingleton (Ext (ModuleCat.of A Y) (ModuleCat.of A M) (i + 1)) := by
  have hΓ : 1 ≤ dominantDimension (Module.End A M) := by
    have := Module.finitePresentation_of_finite A M
    exact le_trans (by norm_num) (two_le_dominantDimension_end_of_projective_of_injective M)
  induction n generalizing Y with
  | zero =>
    have := Module.finitePresentation_of_finite A Y
    simpa using two_le_dominantDimension_linearMap_of_projective_of_injective (A := A) (M := M) Y
  | succ n ih =>
    -- Dimension shifting along `0 → K → Aᵏ → Y → 0`.
    obtain ⟨k, p, hp⟩ := Module.Finite.exists_fin' A Y
    let K := LinearMap.ker p
    have hιp : Function.Exact K.subtype p := LinearMap.exact_subtype_ker_map p
    let S := ModuleCat.shortComplexOfCompEqZero K.subtype p hιp.linearMap_comp_eq_zero
    have hS : S.ShortExact :=
      ModuleCat.shortComplex_shortExact S hιp K.injective_subtype hp
    have : Projective S.X₂ := (IsProjective.iff_projective _).1 inferInstance
    -- `Ext¹_A(Y, M) = 0` exactly when every map `K → M` extends to `Aᵏ`.
    have hext : Subsingleton (Ext (ModuleCat.of A Y) (ModuleCat.of A M) 1) ↔
        Function.Surjective (LinearMap.lcomp (Module.End A M) M K.subtype) :=
      ⟨fun h φ ↦ hS.moduleCat_exists_comp_eq_of_ext_eq_zero (fun x ↦ h.elim x 0) φ,
        fun h ↦ subsingleton_of_forall_eq 0 (hS.moduleCat_ext_eq_zero_of_exists_comp_eq h)⟩
    have hshift (i : ℕ) : Subsingleton (Ext (ModuleCat.of A Y) (ModuleCat.of A M) (i + 2)) ↔
        Subsingleton (Ext (ModuleCat.of A K) (ModuleCat.of A M) (i + 1)) :=
      ⟨fun h ↦ subsingleton_of_forall_eq 0
          (hS.ext_X₁_eq_zero_of_ext_X₃_eq_zero fun e ↦ h.elim e 0),
        fun h ↦ subsingleton_of_forall_eq 0
          (hS.ext_X₃_eq_zero_of_ext_X₁_eq_zero fun e ↦ h.elim e 0)⟩
    -- Once restriction to `K` is surjective, its image is all of `Hom_A(K, M)`.
    have hrange (hr : Function.Surjective (LinearMap.lcomp (Module.End A M) M K.subtype)) :
        CategoryTheory.dominantDimension (ModuleCat.of (Module.End A M)
          (LinearMap.range (LinearMap.lcomp (Module.End A M) M K.subtype))) =
        CategoryTheory.dominantDimension (ModuleCat.of (Module.End A M) (K →ₗ[A] M)) :=
      CategoryTheory.dominantDimension_eq_of_iso
        (LinearEquiv.ofTop _ (LinearMap.range_eq_top.2 hr)).toModuleIso
    rw [show n + 1 + 2 = n + 3 by omega,
      natCast_add_three_le_dominantDimension_linearMap_iff hΓ p hp]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have hr := surjective_lcomp_of_two_le_dominantDimension K.subtype
        (Submodule.injective_subtype _) (le_trans (by exact_mod_cast (by omega : 2 ≤ n + 2)) h)
      have hK := (ih K).1 (by rwa [← hrange hr])
      rintro (_ | i) hi
      · exact hext.2 hr
      · exact (hshift i).2 (hK i (by omega))
    · rw [hrange (hext.1 (h 0 (by omega)))]
      exact (ih K).2 fun i hi ↦ (hshift i).1 (h (i + 1) (by omega))

/-- *Müller's theorem.* Let {lean}`A` be left Noetherian and {lean}`M` a finitely generated
generator over {lean}`A` that is injective over its endomorphism ring $`\Gamma`, and suppose that
$`\Gamma` is Artinian. Then $`\operatorname{dom.dim} \Gamma \ge n + 2` exactly when
$`\operatorname{Ext}^i_A(M, M) = 0` for $`1 \le i \le n`. This is the case $`Y = M` of
{name}`TauCeti.natCast_add_two_le_dominantDimension_linearMap_iff`. -/
theorem natCast_add_two_le_dominantDimension_end_iff_of_injective [IsNoetherianRing A]
    [Module.Finite A M] [Module.IsGenerator A M] [Module.Injective (Module.End A M) M]
    [IsArtinianRing (Module.End A M)] (n : ℕ) :
    ((n + 2 : ℕ) : ℕ∞) ≤ dominantDimension (Module.End A M) ↔
      ∀ i < n, Subsingleton (Ext (ModuleCat.of A M) (ModuleCat.of A M) (i + 1)) := by
  rw [dominantDimension_eq_dominantDimension_of]
  exact natCast_add_two_le_dominantDimension_linearMap_iff n M

open scoped ModuleCat.Algebra in
/-- *Müller's theorem.* Let {lean}`A` be an Artin algebra and $`M` a generator-cogenerator of
$`\operatorname{mod}(A)`. Then the endomorphism ring $`\Gamma` of $`M` has dominant dimension at
least $`n + 2` exactly when $`\operatorname{Ext}^i_A(M, M) = 0` for $`1 \le i \le n`. For $`n = 0`
this is the forward direction of the Morita-Tachikawa correspondence,
{name (scope := "TauCeti.RingTheory.Morita.Tachikawa.Basic")}`TauCeti.two_le_dominantDimension_end`.
-/
theorem natCast_add_two_le_dominantDimension_end_iff (R : Type*) [CommRing R] [IsArtinianRing R]
    [Algebra R A] [Module.Finite R A] (N : FGModuleCat.{u} A) (hN : IsGeneratorCogenerator N)
    (n : ℕ) :
    ((n + 2 : ℕ) : ℕ∞) ≤ dominantDimension (Module.End A N.obj) ↔
      ∀ i < n, Subsingleton (Ext N.obj N.obj (i + 1)) := by
  obtain ⟨hs, hc⟩ := isGeneratorCogenerator_iff.1 hN
  have := IsArtinianRing.of_finite R A
  have : Module.IsGenerator A N.obj := FGModuleCat.isGenerator_of_isSeparator hs
  have := hc.injective_end R
  have : Module.Finite R N.obj := .trans A N.obj
  have := Module.End.isArtinianRing R (A := A) (M := N.obj)
  exact natCast_add_two_le_dominantDimension_end_iff_of_injective n

end TauCeti
