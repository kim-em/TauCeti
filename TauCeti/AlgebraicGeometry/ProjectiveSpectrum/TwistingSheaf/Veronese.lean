/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.BasicOpen
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Functor
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Veronese
public import TauCeti.AlgebraicGeometry.Modules.Sheaf
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.FiniteSet
import scripts.DocRoles

set_option doc.verso true

/-!
# Twisting sheaves and Veronese subalgebras

Let $`A = \bigoplus_n \mathcal{A}(n)` be an $`\mathbb{N}`-graded commutative $`R`-algebra,
$`d \ne 0`, and let $`A^{(d)} = \bigoplus_k \mathcal{A}(d k)` be its Veronese subalgebra
({name}`TauCeti.GradedAlgebra.veronese`), with grading
{name}`TauCeti.GradedAlgebra.veroneseGrading`. The inverse of the isomorphism
{name}`AlgebraicGeometry.Proj.veroneseIso` :
$`\operatorname{Proj} A^{(d)} \cong \operatorname{Proj} A` sends a point $`q` of
$`\operatorname{Proj} A` to its contraction $`q \cap A^{(d)}`
({name}`AlgebraicGeometry.Proj.toIdeal_asHomogeneousIdeal_veroneseIso_inv`).

Over it, a local fraction $`r / s` of degree $`n` for $`A^{(d)}` (so $`r \in \mathcal{A}(d j)`,
$`s \in \mathcal{A}(d i)` and $`j = i + n`) is a local fraction of degree $`d n` for $`A`. We
construct the induced pullback of sections of twisting sheaves

$`\Gamma(U, \mathcal{O}_{\operatorname{Proj} A^{(d)}}(n)) \to \Gamma(V, \mathcal{O}_{\operatorname{Proj} A}(d n))`

for $`V` contained in the preimage of $`U`
({forward}`AlgebraicGeometry.Proj.twistingSheaf.comapVeronese`): it applies the maps of
localizations $`A^{(d)}_{q \cap A^{(d)}} \to A_q` ({name}`Localization.localRingHom`) pointwise.
This is the map underlying the identification of $`\mathcal{O}(n)` on $`\operatorname{Proj} A^{(d)}`
with $`\mathcal{O}(d n)` on $`\operatorname{Proj} A` (Stacks, Lemma 27.11.8 (0B5J)). Let
$`g \in A^{(d)}` be homogeneous of positive degree $`e` in the grading of $`A^{(d)}`, so of degree
$`d e` in $`A`. For $`U = D_+(g) \subseteq \operatorname{Proj} A^{(d)}` and $`V` its full preimage
$`D_+(g) \subseteq \operatorname{Proj} A`, the pullback is bijective
({forward}`AlgebraicGeometry.Proj.twistingSheaf.bijective_comapVeronese_basicOpen`): both sides are
the fractions $`r / g^k` with $`r \in \mathcal{A}(d (k e + n))`.

The construction uses the pointwise pullback of localization-valued functions along a continuous map
and a ring homomorphism contracting prime ideals
({name}`AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.comapFun`). Preservation of local
fractions with the specified degree change is proved by
{name}`AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.isLocallyFraction_comapFun`. Together
these also give the pullback along {name (full := AlgebraicGeometry.Proj.map)}`Proj.map`
({name}`AlgebraicGeometry.Proj.twistingSheaf.comap`); here the inclusion $`A^{(d)} \to A` multiplies
degrees by $`d`.

## Main definitions

* {forward}`AlgebraicGeometry.Proj.twistingSheaf.comapVeronese`: the pullback of sections
  $`\Gamma(U, \mathcal{O}_{\operatorname{Proj} A^{(d)}}(n)) \to \Gamma(V, \mathcal{O}_{\operatorname{Proj} A}(d n))`.

## Main results

* {forward}`AlgebraicGeometry.Proj.twistingSheaf.comapVeronese_const`: the pullback of the fraction
  $`r / s` is the fraction $`r / s`.
* {forward}`AlgebraicGeometry.Proj.twistingSheaf.comapVeronese_toTwistingSheaf`: the section
  $`r / 1` of degree $`j` over $`A^{(d)}` pulls back to the section $`r / 1` of degree $`d j` over
  $`A`.
* {forward}`AlgebraicGeometry.Proj.twistingSheaf.bijective_comapVeronese_basicOpen`: for
  $`g \in A^{(d)}` homogeneous of positive degree, the pullback from
  $`D_+(g) \subseteq \operatorname{Proj} A^{(d)}` to its full preimage
  $`D_+(g) \subseteq \operatorname{Proj} A` is bijective.
* {forward}`AlgebraicGeometry.Proj.twistingSheaf.comap_comapVeronese_comap_eq`: the pullback along
  the Veronese contraction is natural with respect to graded ring homomorphisms, which makes the
  comparisons glue over the charts of a relative $`\operatorname{Proj}`.
* {forward}`AlgebraicGeometry.Proj.pullbackVeroneseTwistingSheafIso`: for the inverse Veronese
  isomorphism $`v : \operatorname{Proj} A \longrightarrow \operatorname{Proj} A^{(d)}`, the
  canonical isomorphism $`v^* \mathcal{O}(n) \cong \mathcal{O}(d n)`.

## References

* [Stacks, Lemma 27.11.8 (0B5J)](https://stacks.math.columbia.edu/tag/0B5J)
-/

public section

noncomputable section

namespace AlgebraicGeometry

open CategoryTheory TopologicalSpace TauCeti.GradedAlgebra ProjectiveSpectrum.TwistingSheaf

universe u

variable {R : Type*} {A : Type u} [CommRing R] [CommRing A] [Algebra R A]
  {𝒜 : ℕ → Submodule R A} [GradedAlgebra 𝒜] {d : ℕ} [NeZero d]

namespace Proj.twistingSheaf

variable {n : ℤ} {U : (Proj (veroneseGrading 𝒜 d)).Opens} {V : (Proj 𝒜).Opens}
  (hUV : V ≤ (veroneseIso 𝒜 d).inv ⁻¹ᵁ U)

/-- *Pullback of sections of twisting sheaves along the Veronese contraction*: for
$`V \subseteq \operatorname{Proj} A` contained in the preimage of
$`U \subseteq \operatorname{Proj} A^{(d)}` under
$`\operatorname{Proj} A \cong \operatorname{Proj} A^{(d)}`, the map
$`\Gamma(U, \mathcal{O}_{\operatorname{Proj} A^{(d)}}(n)) \to \Gamma(V, \mathcal{O}_{\operatorname{Proj} A}(d n))`
applying the maps of localizations $`A^{(d)}_{q \cap A^{(d)}} \to A_q` pointwise. -/
def comapVeronese :
    Γ(twistingSheaf (veroneseGrading 𝒜 d) n, U) →+ Γ(twistingSheaf 𝒜 (d * n), V) where
  toFun s := ⟨comapFun (veroneseIso 𝒜 d).inv.base.hom (veronese 𝒜 d).val.toRingHom
      (toIdeal_asHomogeneousIdeal_veroneseIso_inv 𝒜 d) hUV s.val,
    isLocallyFraction_comapFun (δ := (d * ·)) (fun _ _ ↦ mem_veroneseGrading.mp)
      (fun i j h ↦ by push_cast; rw [h]; ring) s.property⟩
  map_zero' := ext fun _ ↦ (comapFun_apply ..).trans (map_zero _)
  -- Section addition reduces pointwise here. `add_apply` does not unify with the codomain's
  -- inferred addition through the unexposed localization addition instance.
  map_add' _ _ := ext fun _ ↦ (comapFun_apply ..).trans
    ((map_add _ _ _).trans (congrArg₂ (· + ·) (comapFun_apply ..).symm (comapFun_apply ..).symm))

/-- The value of a pulled-back section at {lean}`q` is the image of its value at $`q \cap A^{(d)}`.
-/
@[simp]
theorem comapVeronese_apply (s : Γ(twistingSheaf (veroneseGrading 𝒜 d) n, U)) (q : V) :
    letI := ProjectiveSpectrum.isPrime ((veroneseIso 𝒜 d).inv q.val)
    letI := ProjectiveSpectrum.isPrime q.val
    (comapVeronese hUV s).val q =
      Localization.localRingHom _ _ (veronese 𝒜 d).val.toRingHom
        (toIdeal_asHomogeneousIdeal_veroneseIso_inv 𝒜 d q.val)
        (s.val (⟨(veroneseIso 𝒜 d).inv q.val, hUV q.property⟩ : U)) :=
  comapFun_apply ..

/-- The pullback along the Veronese contraction commutes with restriction. -/
@[simp]
theorem res_comapVeronese {V' : (Proj 𝒜).Opens} (i : V' ⟶ V)
    (s : Γ(twistingSheaf (veroneseGrading 𝒜 d) n, U)) :
    (twistingSheaf 𝒜 (d * n)).presheaf.map i.op (comapVeronese hUV s) =
      comapVeronese (i.le.trans hUV) s :=
  -- after the rewrites the two sides evaluate `s` at the same point, given by different proofs
  ext fun _ ↦ by rw [res_apply, comapVeronese_apply, comapVeronese_apply]; rfl

/-- Pulling back the restriction of a section along the Veronese contraction is pulling back the
section. -/
@[simp]
theorem comapVeronese_res {U' : (Proj (veroneseGrading 𝒜 d)).Opens} (i : U' ⟶ U)
    (hU'V : V ≤ (veroneseIso 𝒜 d).inv ⁻¹ᵁ U')
    (s : Γ(twistingSheaf (veroneseGrading 𝒜 d) n, U)) :
    comapVeronese hU'V ((twistingSheaf (veroneseGrading 𝒜 d) n).presheaf.map i.op s) =
      comapVeronese (hU'V.trans (Scheme.Hom.preimage_mono _ i.le)) s :=
  -- after the rewrites the two sides evaluate `s` at the same point, given by different proofs
  ext fun _ ↦ by rw [comapVeronese_apply, comapVeronese_apply, res_apply]; rfl

/-- The pullback of the fraction $`r / s` of degree {lean}`n` over $`A^{(d)}` is the same fraction,
of degree $`d n`, over {lean}`A`. -/
@[simp]
theorem comapVeronese_const {i j : ℕ} (h : (j : ℤ) = i + n) (r s : veronese 𝒜 d)
    (hr : r ∈ veroneseGrading 𝒜 d j) (hs : s ∈ veroneseGrading 𝒜 d i)
    (hU : U ≤ basicOpen _ s) :
    comapVeronese hUV (const h r s hr hs U hU) =
      const (i := d * i) (j := d * j) (by push_cast; rw [h]; ring) (r : A) (s : A)
        (mem_veroneseGrading.mp hr) (mem_veroneseGrading.mp hs) V
        ((hUV.trans (Scheme.Hom.preimage_mono _ hU)).trans
          (veroneseIso_inv_preimage_basicOpen 𝒜 d s).le) :=
  ext <| comapFun_const (toIdeal_asHomogeneousIdeal_veroneseIso_inv 𝒜 d) hUV (δ := (d * ·))
    (fun _ _ ↦ mem_veroneseGrading.mp) (fun i j h ↦ by push_cast; rw [h]; ring) h r s hr hs hU

/-- The section $`r / 1` induced by an element {lean}`r` of degree {lean}`j` of $`A^{(d)}` pulls
back to the section $`r / 1` induced by {lean}`r` as an element of degree $`d j` of {lean}`A`. -/
@[simp]
theorem comapVeronese_toTwistingSheaf {j : ℕ} (h : (j : ℤ) = n) (r : veroneseGrading 𝒜 d j) :
    comapVeronese hUV (toTwistingSheaf (veroneseGrading 𝒜 d) h U r) =
      toTwistingSheaf 𝒜 (j := d * j) (by rw [← h]; push_cast; rfl) V
        ⟨r, mem_veroneseGrading.mp r.property⟩ := by
  rw [toTwistingSheaf_eq_const, comapVeronese_const, toTwistingSheaf_eq_const]
  exact const_ext (by simp)

/-- *Pullback along the Veronese contraction is bijective on standard opens.* For $`g \in A^{(d)}`
homogeneous of positive degree, the preimage of $`D_+(g) \subseteq \operatorname{Proj} A^{(d)}` is
$`D_+(g) \subseteq \operatorname{Proj} A`
({name}`AlgebraicGeometry.Proj.veroneseIso_inv_preimage_basicOpen`), and the pullback
$`\Gamma(D_+(g), \mathcal{O}_{\operatorname{Proj} A^{(d)}}(n)) \to \Gamma(D_+(g), \mathcal{O}_{\operatorname{Proj} A}(d n))`
is bijective: both sides are the fractions $`r / g^k` with $`r \in \mathcal{A}(d (k e + n))`, where
$`e > 0` is the degree of {lean}`g` in the grading of $`A^{(d)}`, so that $`g \in \mathcal{A}(d e)`.
-/
theorem bijective_comapVeronese_basicOpen {e : ℕ} {g : veronese 𝒜 d}
    (hg : g ∈ veroneseGrading 𝒜 d e) (he : 0 < e) :
    Function.Bijective (comapVeronese (n := n) (U := basicOpen (veroneseGrading 𝒜 d) g)
      (V := basicOpen 𝒜 (g : A)) (veroneseIso_inv_preimage_basicOpen 𝒜 d g).ge) := by
  have hgA : (g : A) ∈ 𝒜 (d * e) := mem_veroneseGrading.mp hg
  have hde : 0 < d * e := Nat.mul_pos (NeZero.pos d) he
  refine ⟨(injective_iff_map_eq_zero _).2 fun s hs ↦ ?_, fun t ↦ ?_⟩
  · -- `s = r / gᵏ` over `A^{(d)}` vanishes over `A`, so a power of `g` kills `r` in `A^{(d)}`
    obtain ⟨k, j, h, r, hr, rfl⟩ := exists_eq_const_basicOpen (𝒜 := veroneseGrading 𝒜 d) hg he s
    obtain ⟨N, hN⟩ := (const_eq_zero_iff (HomogeneousIdeal.mem_irrelevant_of_mem 𝒜 hde hgA) ..).1
      ((comapVeronese_const ..).symm.trans hs)
    exact (const_eq_zero_iff (HomogeneousIdeal.mem_irrelevant_of_mem _ he hg) ..).2
      ⟨N, Subtype.ext (by simpa using hN)⟩
  · obtain ⟨k, j, h, r, hr, rfl⟩ := exists_eq_const_basicOpen (𝒜 := 𝒜) hgA hde t
    -- the numerator has degree `j = d (k e + n)`, so it lies in `A^{(d)}`
    have hnn : (0 : ℤ) ≤ k * e + n := by
      have hj := Int.natCast_nonneg j
      push_cast at h
      rw [h, mul_left_comm (k : ℤ), ← mul_add] at hj
      exact nonneg_of_mul_nonneg_right hj (by exact_mod_cast NeZero.pos d)
    have hj' : ((k * e + n).toNat : ℤ) = k * e + n := Int.toNat_of_nonneg hnn
    have hjd' : (j : ℤ) = d * (k * e + n).toNat := by rw [h, hj']; push_cast; ring
    have hjd : j = d * (k * e + n).toNat := by exact_mod_cast hjd'
    have hr' : r ∈ 𝒜 (d * (k * e + n).toNat) := hjd ▸ hr
    have hgk : g ^ k ∈ veroneseGrading 𝒜 d (k * e) := by
      simpa [mul_comm] using SetLike.pow_mem_graded k hg
    refine ⟨const (i := k * e) (j := (k * e + n).toNat) (by rw [hj']; push_cast; ring)
      ⟨r, mem_veronese_of_mem hr'⟩ (g ^ k) (mem_veroneseGrading.mpr hr') hgk _
      fun x hx hgk ↦ hx (x.isPrime.mem_of_pow_mem k hgk), ?_⟩
    exact (comapVeronese_const ..).trans (const_ext (by simp [mul_comm]))

/-- Pullback along the Veronese contraction is linear over pullback of functions. -/
theorem comapVeronese_smul
    (a : Γ(Proj (veroneseGrading 𝒜 d), U)) (s : Γ(twistingSheaf (veroneseGrading 𝒜 d) n, U)) :
    comapVeronese hUV (a • s) =
      (veroneseIso 𝒜 d).inv.appLE U V hUV a • comapVeronese hUV s := by
  refine ext fun x ↦ ?_
  -- At each point, scalar multiplication is multiplication in the prime localization.
  rw [comapVeronese_apply, smul_apply, smul_apply, comapVeronese_apply, map_mul,
    val_veroneseIso_inv_appLE_apply]
  -- The evaluations use the same point with different membership proofs.
  rfl

end Proj.twistingSheaf

section Naturality

namespace Proj.twistingSheaf

variable {R₁ A₁ R₂ A₂ B₁ B₂ τ₁ τ₂ : Type u} [CommRing R₁] [CommRing A₁] [Algebra R₁ A₁]
  [CommRing R₂] [CommRing A₂] [Algebra R₂ A₂]
  {𝒜₁ : ℕ → Submodule R₁ A₁} [GradedAlgebra 𝒜₁] {𝒜₂ : ℕ → Submodule R₂ A₂} [GradedAlgebra 𝒜₂]
  [CommRing B₁] [SetLike τ₁ B₁] [AddSubgroupClass τ₁ B₁] {ℬ₁ : ℕ → τ₁} [GradedRing ℬ₁]
  [CommRing B₂] [SetLike τ₂ B₂] [AddSubgroupClass τ₂ B₂] {ℬ₂ : ℕ → τ₂} [GradedRing ℬ₂]

/-- *The Veronese comparison of twisting sheaves is natural.* Let $`\psi_i : B_i \to A_i^{(d)}` be
graded ring homomorphisms into Veronese subalgebras, and $`r : A_1 \to A_2`, $`r' : B_1 \to B_2`
graded ring homomorphisms with $`\psi_2 \circ r' = r^{(d)} \circ \psi_1`, where $`r^{(d)}` is the
restriction of {lean}`r` to the Veronese subalgebras. Then pulling a section of $`\mathcal{O}(n)` on
$`\operatorname{Proj} B_1` back along {lean}`ψ₁`, then to $`\mathcal{O}(d n)` on
$`\operatorname{Proj} A_1` along the Veronese contraction, then along {lean}`r`, agrees with pulling
it back along {lean}`r'`, then {lean}`ψ₂`, then the Veronese contraction of {lean}`A₂`, over any
opens for which both composites are defined. -/
theorem comap_comapVeronese_comap_eq
    (ψ₁ : ℬ₁ →+*ᵍ veroneseGrading 𝒜₁ d)
    (hψ₁ : HomogeneousIdeal.irrelevant (veroneseGrading 𝒜₁ d) ≤
      (HomogeneousIdeal.irrelevant ℬ₁).map ψ₁)
    (ψ₂ : ℬ₂ →+*ᵍ veroneseGrading 𝒜₂ d)
    (hψ₂ : HomogeneousIdeal.irrelevant (veroneseGrading 𝒜₂ d) ≤
      (HomogeneousIdeal.irrelevant ℬ₂).map ψ₂)
    (r : 𝒜₁ →+*ᵍ 𝒜₂)
    (hr : HomogeneousIdeal.irrelevant 𝒜₂ ≤ (HomogeneousIdeal.irrelevant 𝒜₁).map r)
    (r' : ℬ₁ →+*ᵍ ℬ₂)
    (hr' : HomogeneousIdeal.irrelevant ℬ₂ ≤ (HomogeneousIdeal.irrelevant ℬ₁).map r')
    (e : ψ₂.comp r' = (veroneseMap d r).comp ψ₁) {n : ℤ}
    {W : (Proj ℬ₁).Opens} {W₁ : (Proj (veroneseGrading 𝒜₁ d)).Opens} {V₁ : (Proj 𝒜₁).Opens}
    {W₂ : (Proj ℬ₂).Opens} {W₂' : (Proj (veroneseGrading 𝒜₂ d)).Opens} {V₂ : (Proj 𝒜₂).Opens}
    (h₁ : W₁.carrier ⊆ ProjectiveSpectrum.comap ψ₁ hψ₁ ⁻¹' W.carrier)
    (h₂ : V₁ ≤ (veroneseIso 𝒜₁ d).inv ⁻¹ᵁ W₁)
    (h₃ : V₂.carrier ⊆ ProjectiveSpectrum.comap r hr ⁻¹' V₁.carrier)
    (h₄ : W₂.carrier ⊆ ProjectiveSpectrum.comap r' hr' ⁻¹' W.carrier)
    (h₅ : W₂'.carrier ⊆ ProjectiveSpectrum.comap ψ₂ hψ₂ ⁻¹' W₂.carrier)
    (h₆ : V₂ ≤ (veroneseIso 𝒜₂ d).inv ⁻¹ᵁ W₂') (s : Γ(twistingSheaf ℬ₁ n, W)) :
    comap r hr h₃ (comapVeronese h₂ (comap ψ₁ hψ₁ h₁ s)) =
      comapVeronese h₆ (comap ψ₂ hψ₂ h₅ (comap r' hr' h₄ s)) := by
  have hP (y : Proj 𝒜₂) : ProjectiveSpectrum.comap ψ₁ hψ₁
      ((veroneseIso 𝒜₁ d).inv (ProjectiveSpectrum.comap r hr y)) =
        ProjectiveSpectrum.comap r' hr' (ProjectiveSpectrum.comap ψ₂ hψ₂
          ((veroneseIso 𝒜₂ d).inv y)) := by
    have h : map r hr ≫ (veroneseIso 𝒜₁ d).inv ≫ map ψ₁ hψ₁ =
        (veroneseIso 𝒜₂ d).inv ≫ map ψ₂ hψ₂ ≫ map r' hr' := by
      rw [← Category.assoc, map_comp_veroneseIso_inv, Category.assoc, ← map_comp,
        map_congr e.symm _ (HomogeneousIdeal.irrelevant_le_map_comp hr' hψ₂), map_comp]
    exact congrArg (fun f ↦ f y) h
  refine ext fun z ↦ ?_
  let := ProjectiveSpectrum.isPrime z.val
  let := ProjectiveSpectrum.isPrime ((veroneseIso 𝒜₁ d).inv (ProjectiveSpectrum.comap r hr z.val))
  let := ProjectiveSpectrum.isPrime ((veroneseIso 𝒜₂ d).inv z.val)
  simp only [comap_apply, comapVeronese_apply]
  -- The section formulas use scheme points, while `localizationsMap_def` uses projective
  -- spectrum points. `erw` identifies these carriers at this boundary; ordinary `rw` does not.
  erw [localizationsMap_def r hr z.val, localizationsMap_def ψ₁ hψ₁ _,
    localizationsMap_def ψ₂ hψ₂ _, localizationsMap_def r' hr' _]
  simp only [← RingHom.comp_apply]
  -- Compose the localization homomorphisms using Mathlib's API; `erw` also identifies
  -- the scheme-point and projective-spectrum presentations in the prime-ideal instances.
  erw [← Localization.localRingHom_comp _ _ _ ψ₁.toRingHom rfl
      (veronese 𝒜₁ d).val.toRingHom _,
    ← Localization.localRingHom_comp _ _ _
      ((veronese 𝒜₁ d).val.toRingHom.comp ψ₁.toRingHom) _ r.toRingHom _,
    ← Localization.localRingHom_comp _ _ _ r'.toRingHom rfl ψ₂.toRingHom rfl,
    ← Localization.localRingHom_comp _ _ _ (ψ₂.toRingHom.comp r'.toRingHom) _
      (veronese 𝒜₂ d).val.toRingHom _]
  have ering : ((veronese 𝒜₂ d).val.toRingHom.comp ψ₂.toRingHom).comp r'.toRingHom =
      (r.toRingHom.comp (veronese 𝒜₁ d).val.toRingHom).comp ψ₁.toRingHom := by
    ext b
    exact congrArg Subtype.val (DFunLike.congr_fun e b)
  have hp : (⟨ProjectiveSpectrum.comap ψ₁ hψ₁
      ((veroneseIso 𝒜₁ d).inv (ProjectiveSpectrum.comap r hr z.val)),
        h₁ (h₂ (h₃ z.property))⟩ : W) =
      ⟨ProjectiveSpectrum.comap r' hr' (ProjectiveSpectrum.comap ψ₂ hψ₂
        ((veroneseIso 𝒜₂ d).inv z.val)), h₄ (h₅ (h₆ z.property))⟩ :=
    Subtype.ext (hP z.val)
  let eval (p : W) (f : B₁ →+* A₂)
      (hf : p.val.asHomogeneousIdeal.toIdeal = z.val.asHomogeneousIdeal.toIdeal.comap f) :=
    let := ProjectiveSpectrum.isPrime p.val
    Localization.localRingHom _ _ f hf (s.val p)
  -- Package the dependent source ideal so rewriting the point also transports the section value.
  change eval ⟨_, h₁ (h₂ (h₃ z.property))⟩
      ((r.toRingHom.comp (veronese 𝒜₁ d).val.toRingHom).comp ψ₁.toRingHom) _ =
    eval ⟨_, h₄ (h₅ (h₆ z.property))⟩
      (((veronese 𝒜₂ d).val.toRingHom.comp ψ₂.toRingHom).comp r'.toRingHom) _
  simp only [hp, ering]

end Proj.twistingSheaf

end Naturality


namespace Proj

open Scheme.Modules twistingSheaf

variable (𝒜 d) in
/-- The comparison $`\mathcal{O}(n) \longrightarrow v_* \mathcal{O}(d n)` for
$`v : \operatorname{Proj} A \longrightarrow \operatorname{Proj} A^{(d)}` the inverse Veronese
isomorphism. It pulls sections back by the inclusion on localizations, following
{name}`AlgebraicGeometry.Proj.twistingSheafMap` with degrees rescaled by {lean}`d`. -/
def veroneseTwistingSheafMap (n : ℤ) :
    twistingSheaf (veroneseGrading 𝒜 d) n ⟶
      (pushforward (veroneseIso 𝒜 d).inv).obj (twistingSheaf 𝒜 (d * n)) where
  val := {
    app U := ModuleCat.ofHom (X := (twistingSheaf (veroneseGrading 𝒜 d) n).val.obj U)
      (Y := ((pushforward (veroneseIso 𝒜 d).inv).obj (twistingSheaf 𝒜 (d * n))).val.obj U)
        { toFun := comapVeronese (U := U.unop) le_rfl
          map_add' := map_add _
          map_smul' a s := (comapVeronese_smul le_rfl a s).trans
            (congrArg (· • comapVeronese (𝒜 := 𝒜) (d := d) (U := U.unop) le_rfl s)
              (ConcreteCategory.congr_hom (Scheme.Hom.appLE_eq_app _) a)) }
    naturality i := ModuleCat.hom_ext (LinearMap.ext fun s ↦
      (comapVeronese_res i.unop le_rfl s).trans (res_comapVeronese le_rfl _ s).symm) }

/-- The comparison on sections is {name}`comapVeronese` to the full preimage of the open. -/
@[simp]
theorem veroneseTwistingSheafMap_app (n : ℤ) (U : (Proj (veroneseGrading 𝒜 d)).Opens) :
    (veroneseTwistingSheafMap 𝒜 d n).app U = AddCommGrpCat.ofHom
      (comapVeronese (U := U) le_rfl) :=
  (rfl)

/-- The section comparison $`\mathcal{O}(n) \longrightarrow v_* \mathcal{O}(d n)` along the inverse
Veronese isomorphism $`v` is an isomorphism of sheaves of modules. -/
instance isIso_veroneseTwistingSheafMap (n : ℤ) : IsIso (veroneseTwistingSheafMap 𝒜 d n) := by
  -- It suffices to check bijectivity on the basis of positive-degree standard opens.
  refine Hom.isIso_of_isBasis _ (isBasis_basicOpen_pos (veroneseGrading 𝒜 d))
    fun ⟨k, f⟩ ↦ (ConcreteCategory.isIso_iff_bijective _).mpr ?_
  rw [veroneseTwistingSheafMap_app]
  let U := basicOpen (veroneseGrading 𝒜 d) (f : veronese 𝒜 d)
  have aux (W : (Proj 𝒜).Opens) (h : W = (veroneseIso 𝒜 d).inv ⁻¹ᵁ U)
      (hb : Function.Bijective (comapVeronese (n := n) h.le)) :
      Function.Bijective (comapVeronese (n := n) (U := U) le_rfl) :=
    h ▸ hb
  exact aux _ (veroneseIso_inv_preimage_basicOpen 𝒜 d f).symm
    (bijective_comapVeronese_basicOpen f.property k.pos)

variable (𝒜 d) in
/-- The pullback of $`\mathcal{O}(n)` along
$`\operatorname{Proj} A \longrightarrow \operatorname{Proj} A^{(d)}` is canonically
$`\mathcal{O}(d n)` (Stacks, Lemma 27.11.8). -/
def pullbackVeroneseTwistingSheafIso (n : ℤ) :
    (pullback (veroneseIso 𝒜 d).inv).obj (twistingSheaf (veroneseGrading 𝒜 d) n) ≅
      twistingSheaf 𝒜 (d * n) :=
  asIso ((pullback (veroneseIso 𝒜 d).inv).map (veroneseTwistingSheafMap 𝒜 d n) ≫
    (pullbackPushforwardAdjunction (veroneseIso 𝒜 d).inv).counit.app _)

/-- The pullback comparison is adjoint to the map that pulls back sections. -/
@[simp]
theorem pullbackVeroneseTwistingSheafIso_hom (n : ℤ) :
    (pullbackVeroneseTwistingSheafIso 𝒜 d n).hom =
      ((pullbackPushforwardAdjunction (veroneseIso 𝒜 d).inv).homEquiv _ _).symm
        (veroneseTwistingSheafMap 𝒜 d n) := by
  rw [pullbackVeroneseTwistingSheafIso, asIso_hom, Adjunction.homEquiv_counit]

end Proj

end AlgebraicGeometry
