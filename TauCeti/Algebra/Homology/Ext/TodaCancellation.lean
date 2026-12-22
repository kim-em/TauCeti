/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Ext.PushoutEquiv
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExtClass
import scripts.DocRoles

set_option doc.verso true

/-!
# The Toda cancellation lemma

Let $`0 \to S_1 \to S_2 \to S_3 \to 0` and $`0 \to T_1 \to T_2 \to T_3 \to 0` be short exact
sequences in an abelian category, and let $`\eta \in \operatorname{Ext}^2(S_3, T_1)` be the
extension class of the first followed by that of the second pulled back along a map
$`n : S_1 \longrightarrow T_3`. Given a monomorphism $`i : W' \longrightarrow W` intertwining
$`\delta' : W' \longrightarrow W'` and $`\delta : W \longrightarrow W`, and maps from $`W` and
$`W'` into the two sequences, the class $`\eta` can be cancelled after any exact functor $`\Phi`
that makes the cokernel of $`i` acyclic for a coefficient $`F`: there are
$`j : B \longrightarrow S_3`, $`y : Z_0 \longrightarrow K` and a class
$`\omega \in \operatorname{TotalExt}(B, K)` such that $`j` has a lifting property, and after every
such $`\Phi` the product with $`\Phi \omega` is onto and
$`\Phi(j)^* (\Phi(\eta)\, m) = \Phi(\omega)\, s` implies $`\Phi(\varepsilon)^* m = \Phi(y)^* s` for
$`\varepsilon = z \gg \kappa`.

* {forward}`CategoryTheory.Abelian.TotalExt.IsTodaCancellation`: the three properties of
  $`(j, y, \omega)`.
* {forward}`CategoryTheory.Abelian.TotalExt.exists_isTodaCancellation`: such data exist.

Here $`\omega` is the product of the extension classes of the two halves of the four-term exact
sequence $`0 \to \ker \sigma \to P \to W \to \operatorname{coker} \sigma \to 0`, where
$`\sigma : P \longrightarrow W` is the map $`(i, \delta)` out of the pushout $`P` of $`\delta'` and
$`i`.

The clauses about exact functors quantify over target categories $`\mathcal{B}` in
{forward_lean (ns := CategoryTheory.Abelian.TotalExt)}`Type u'` with
{forward_lean (ns := CategoryTheory.Abelian.TotalExt)}`[Category.{v'} ℬ]` and
{forward_lean (ns := CategoryTheory.Abelian.TotalExt)}`[HasExt.{w'} ℬ]`; these universes are
explicit parameters of {forward}`CategoryTheory.Abelian.TotalExt.IsTodaCancellation`, and
{forward}`CategoryTheory.Abelian.TotalExt.exists_isTodaCancellation` provides the same data for all
of them.

## References

* ShortProof: the grh-lean project, https://github.com/lsernau/grh-lean, file
  src/Lib/Cohomology/ProjectiveLine/TiltedLineFormula.lean (the source's Toda cancellation
  predicate and its existence lemma); Apache 2.0, Copyright 2026 Anthropic, PBC. The definitions
  and results are adapted from these declarations, stated here for an arbitrary abelian category.
-/

public section

open CategoryTheory Limits DirectSum

universe w w' v u v' u'

namespace CategoryTheory.Abelian.TotalExt

variable {𝒜 : Type u} [Category.{v} 𝒜] [Abelian 𝒜] [HasExt.{w} 𝒜] {W' W Z₀ : 𝒜}

/-- Fix $`i : W' \longrightarrow W`, $`\delta : W \longrightarrow W`, $`q : W \longrightarrow X`, a
class $`\eta \in \operatorname{Ext}^2(X, Y)` and $`\varepsilon : Z_0 \longrightarrow Y`. The maps
$`j : B \longrightarrow X`, $`y : Z_0 \longrightarrow K` and the class
$`\omega \in \operatorname{TotalExt}(B, K)` _cancel_ {lean}`η` if {lean}`j` has a lifting property
and, after any exact functor $`\Phi` from $`\mathcal{A}` to $`\mathcal{B}` that makes the cokernel
of {lean}`i` acyclic for a coefficient $`F`, the product with $`\Phi \omega` is onto and
$`\Phi(j)^* (\Phi(\eta)\, m)` determines $`\Phi(\varepsilon)^* m`. The target categories range over
$`\mathcal{B}` in {lean}`Type u'` with {forward_lean}`[Category.{v'} ℬ]` and a {name}`HasExt`
instance on ℬ at universe $`w'`. -/
structure IsTodaCancellation {X Y B K : 𝒜} (i : W' ⟶ W) (δ : W ⟶ W) (q : W ⟶ X)
    (η : Ext.{w} X Y 2) (ε : Z₀ ⟶ Y) (j : B ⟶ X) (y : Z₀ ⟶ K) (ω : TotalExt.{w} B K) :
    Prop where
  /-- If {lean}`g` kills {lean}`i` and {lean}`δ` and $`g \gg r = q \gg s`, then $`j \gg s` lifts
  along {lean}`r`. -/
  exists_lift {Q R : 𝒜} (g : W ⟶ Q) (r : Q ⟶ R) (s : X ⟶ R) (hi : i ≫ g = 0)
    (hδ : δ ≫ g = 0) (hr : g ≫ r = q ≫ s) : ∃ t : B ⟶ Q, t ≫ r = j ≫ s
  /-- After {lean}`Φ`, if $`\Phi(j)^* (\Phi(\eta)\, m) = \Phi(\omega)\, s`, then
  $`\Phi(\varepsilon)^* m = \Phi(y)^* s`. -/
  pullback_eq {ℬ : Type u'} [Category.{v'} ℬ] [Abelian ℬ] [HasExt.{w'} ℬ] (Φ : 𝒜 ⥤ ℬ)
    [Φ.Additive] [PreservesFiniteLimits Φ] [PreservesFiniteColimits Φ] {F : ℬ}
    (h_acyclic : ∀ n : ℕ, Subsingleton (Ext.{w'} (Φ.obj (cokernel i)) F n))
    (m : TotalExt.{w'} (Φ.obj Y) F) (s : TotalExt.{w'} (Φ.obj K) F)
    (h_eq : comp (mk₀ (Φ.map j)) (comp (map Φ (of _ 2 η)) m) = comp (map Φ ω) s) :
    comp (mk₀ (Φ.map ε)) m = comp (mk₀ (Φ.map y)) s
  /-- After {lean}`Φ`, the product with $`\Phi \omega` is onto. -/
  surjective {ℬ : Type u'} [Category.{v'} ℬ] [Abelian ℬ] [HasExt.{w'} ℬ] (Φ : 𝒜 ⥤ ℬ)
    [Φ.Additive] [PreservesFiniteLimits Φ] [PreservesFiniteColimits Φ] {F : ℬ}
    (h_acyclic : ∀ n : ℕ, Subsingleton (Ext.{w'} (Φ.obj (cokernel i)) F n)) :
    Function.Surjective (comp (Z := F) (map.{w, w'} Φ ω))

/-- To check {name}`IsTodaCancellation`, it suffices to have the lifting property of {lean}`j`, a
map $`u : K \longrightarrow Y` with $`\omega\, u = j^* \eta` and $`y \gg u = \varepsilon`, and
bijectivity of the product with $`\Phi \omega` after every exact functor $`\Phi` that makes the
cokernel of {lean}`i` acyclic for $`F`. -/
theorem IsTodaCancellation.of_bijective {X Y B K : 𝒜} {i : W' ⟶ W} {δ : W ⟶ W} {q : W ⟶ X}
    {η : Ext.{w} X Y 2} {ε : Z₀ ⟶ Y} {j : B ⟶ X} {y : Z₀ ⟶ K} {ω : TotalExt.{w} B K}
    (h_lift : ∀ {Q R : 𝒜} (g : W ⟶ Q) (r : Q ⟶ R) (s : X ⟶ R), i ≫ g = 0 → δ ≫ g = 0 →
      g ≫ r = q ≫ s → ∃ t : B ⟶ Q, t ≫ r = j ≫ s)
    (u : K ⟶ Y) (h_class : comp ω (mk₀ u) = comp (mk₀ j) (of _ 2 η)) (hyu : y ≫ u = ε)
    (h_bij : ∀ {ℬ : Type u'} [Category.{v'} ℬ] [Abelian ℬ] [HasExt.{w'} ℬ] (Φ : 𝒜 ⥤ ℬ)
      [Φ.Additive] [PreservesFiniteLimits Φ] [PreservesFiniteColimits Φ] {F : ℬ},
      (∀ n : ℕ, Subsingleton (Ext.{w'} (Φ.obj (cokernel i)) F n)) →
      Function.Bijective (comp (Z := F) (map.{w, w'} Φ ω))) :
    IsTodaCancellation.{w, w', v, u, v', u'} i δ q η ε j y ω where
  exists_lift := h_lift
  surjective Φ _ _ _ _ h_acyclic := (h_bij Φ h_acyclic).2
  pullback_eq {ℬ} _ _ _ Φ _ _ _ F h_acyclic m s hs := by
    -- Cancel `Φ ω` in `Φ(j)^* (Φ(η) m) = Φ(ω) s` to get `s = Φ(u)^* m`, then use `ε = y ≫ u`.
    have h_nat := congrArg (map Φ) h_class
    simp only [map_comp, map_mk₀] at h_nat
    have hs_eq : comp (mk₀ (Φ.map u)) m = s := (h_bij Φ h_acyclic).1 <| by
      rw [← hs, ← comp_assoc, h_nat, comp_assoc]
    rw [← hs_eq, ← comp_assoc, mk₀_comp_mk₀, ← Φ.map_comp, hyu]

/-- Let {lean}`S`, {lean}`T` be short exact, {lean}`i` a monomorphism with
$`\delta' \gg i = i \gg \delta`, $`z \gg \delta = 0`, {lean}`f : W ⟶ S.X₂` with $`\delta \gg f = 0`
and {lean}`i ≫ f = α₁ ≫ S.f`, and {lean}`α : W' ⟶ T.X₂` with {lean}`α ≫ T.g = α₁ ≫ n` and
{lean}`δ' ≫ α = i ≫ κ ≫ T.f`. Let $`\eta` be the extension class of {lean}`S` followed by that of
{lean}`T` pulled back along {lean}`n`, and set $`q` to be {lean}`f ≫ S.g` and
$`\varepsilon = z \gg \kappa`. Then there are $`j` from $`B` to {lean}`S.X₃`,
$`y : Z_0 \longrightarrow K` and $`\omega \in \operatorname{TotalExt}(B, K)` that cancel $`\eta`.
-/
theorem exists_isTodaCancellation {S T : ShortComplex 𝒜} {i : W' ⟶ W} [Mono i] {δ' : W' ⟶ W'}
    {δ : W ⟶ W} (h_comm : δ' ≫ i = i ≫ δ) (z : Z₀ ⟶ W) (hz : z ≫ δ = 0) (hS : S.ShortExact)
    (hT : T.ShortExact) (f : W ⟶ S.X₂) (α : W' ⟶ T.X₂) (κ : W ⟶ T.X₁) (n : S.X₁ ⟶ T.X₃)
    (α₁ : W' ⟶ S.X₁) (hα₁ : α₁ ≫ S.f = i ≫ f) (hδf : δ ≫ f = 0)
    (hα : δ' ≫ α = i ≫ κ ≫ T.f) (hn : α₁ ≫ n = α ≫ T.g) :
    ∃ (B K : 𝒜) (j : B ⟶ S.X₃) (y : Z₀ ⟶ K) (ω : TotalExt.{w} B K),
      IsTodaCancellation.{w, w', v, u, v', u'} i δ (f ≫ S.g)
        (hS.extClass.comp ((Ext.mk₀ n).comp hT.extClass (zero_add 1)) one_add_one_eq_two)
        (z ≫ κ) j y ω := by
  -- `σ` is the map `(i, δ)` out of the pushout of `δ'` and `i`; `ω` is the product of the
  -- classes of `0 → coimage σ → W → coker → 0` and `0 → ker σ → P → coimage σ → 0`.
  let σ : pushout δ' i ⟶ W := pushout.desc i δ h_comm
  let ι : Abelian.coimage σ ⟶ W := Abelian.factorThruCoimage σ
  have c₁ : (ShortComplex.mk ι (cokernel.π ι) (cokernel.condition ι)).ShortExact :=
    .mk (ShortComplex.exact_cokernel ι)
  have c₂ : (ShortComplex.mk (kernel.ι σ) (cokernel.π (kernel.ι σ))
      (cokernel.condition (kernel.ι σ))).ShortExact :=
    .mk (ShortComplex.exact_cokernel (kernel.ι σ))
  let ω : TotalExt.{w} (cokernel ι) (kernel σ) := comp (of _ 1 c₁.extClass) (of _ 1 c₂.extClass)
  have := hS.mono_f
  have := hT.mono_f
  -- `f` restricts to `β` on the coimage of `σ` and induces `j` on the cokernel.
  have hδα₁ : δ' ≫ α₁ = i ≫ 0 := by simp [← cancel_mono S.f, reassoc_of% h_comm, hα₁, hδf]
  have h_square :
      CommSq (pushout.desc α₁ 0 hδα₁) (cokernel.π (kernel.ι σ)) S.f (ι ≫ f) :=
    ⟨by ext1 <;> simp [ι, σ, hα₁, hδf]⟩
  let β : Abelian.coimage σ ⟶ S.X₁ := h_square.lift
  have hβ : cokernel.π (kernel.ι σ) ≫ β = pushout.desc α₁ 0 hδα₁ := h_square.fac_left
  have hβf : β ≫ S.f = ι ≫ f := h_square.fac_right
  let j : cokernel ι ⟶ S.X₃ := cokernel.desc ι (f ≫ S.g) (by simp [← reassoc_of% hβf])
  -- `τ = (α, κ ≫ T.f)` lies over `β ≫ n` and restricts to `u` on the kernel of `σ`.
  let τ : pushout δ' i ⟶ T.X₂ := pushout.desc α (κ ≫ T.f) hα
  have hτ : τ ≫ T.g = cokernel.π (kernel.ι σ) ≫ β ≫ n := by
    ext1 <;> simp [τ, hn, reassoc_of% hβ]
  obtain ⟨u, hu⟩ : ∃ u : kernel σ ⟶ T.X₁, u ≫ T.f = kernel.ι σ ≫ τ :=
    hT.exact.lift' (kernel.ι σ ≫ τ) (by simp [hτ])
  let y : Z₀ ⟶ kernel σ := kernel.lift σ (z ≫ pushout.inr δ' i) (by simp [σ, hz])
  have hyu : y ≫ u = z ≫ κ := by simp [← cancel_mono T.f, y, τ, hu]
  -- The product with `Φ ω` is bijective because `Φ σ` is an equivalence for `F`.
  have h_bij {ℬ : Type u'} [Category.{v'} ℬ] [Abelian ℬ] [HasExt.{w'} ℬ] (Φ : 𝒜 ⥤ ℬ)
      [Φ.Additive] [PreservesFiniteLimits Φ] [PreservesFiniteColimits Φ] {F : ℬ}
      (h_acyclic : ∀ k : ℕ, Subsingleton (Ext.{w'} (Φ.obj (cokernel i)) F k)) :
      Function.Bijective (comp (Z := F) (map.{w, w'} Φ ω)) := by
    refine bijective_comp_map_extClass_comp_extClass c₁ c₂ Φ ?_
    rw [← isExtEquivFor_iff_bijective_totalExt_mk₀_comp, Abelian.coimage.fac]
    exact isExtEquivFor_map_pushout_desc h_comm Φ h_acyclic
  refine ⟨_, _, j, y, ω, .of_bijective (fun e r s hi hδ hr ↦ ?_) u
    (comp_extClass_comp_extClass_mk₀ hS hT c₁ c₂ ⟨β, f, j, hβf, (cokernel.π_desc ..).symm⟩
      ⟨u, τ, β ≫ n, hu, hτ⟩ n rfl) hyu h_bij⟩
  -- `e` kills the image of `σ`, so it factors through the cokernel of `ι`.
  have h_ι_e : ι ≫ e = 0 := by
    refine coequalizer.hom_ext ?_
    ext1 <;> simp [ι, σ, hi, hδ]
  exact ⟨cokernel.desc ι e h_ι_e, coequalizer.hom_ext (by simp [j, hr])⟩

end CategoryTheory.Abelian.TotalExt
