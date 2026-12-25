/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdaptedPoint.FrameVector.WeilData
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Vacuum.AdaptedPoint
import TauCeti.NumberTheory.NumberField.CMField.AdeleStar.ProjectPlaces
import scripts.DocRoles

set_option doc.verso true

/-!
# The mixed law at adapted points

Let $`D` be an isotropic splitting of a framed hermitian space $`V` over $`V_0` along $`p`, $`g` a
point of the adelic unitary group $`G(s)`, $`t \in \operatorname{GL}_p(\mathbb{A})`, and $`F` the
adelic frames of $`D` seen from $`g` and scaled by $`t`,
$`F(a, b, w) = g^{-1} x^{-1}(l (t^{-1})^* a + k t b + \iota x_0 w)`
({name}`TauCeti.IsotropicSplitting.adelicFramesAt`). Let
$`T_{\xi} : \mathcal{S}(V) \to \mathcal{S}(V_0)`, $`\xi \in \mathbb{A}^p`, be a family of bounded
maps with the mixed law of $`D` ({name}`TauCeti.IsotropicSplitting.IsMixedLaw`), for instance the
slices. Moving $`\varrho(F(a, b, w))` past the Weil operator $`\omega(g)` turns the mixed law into a
law for the maps $`T_{(t^{-1})^* \xi} \circ \omega(g)` in the coordinates of $`F`. For $`g` adapted
to $`t` the finite frames are integral, and this law computes the values
$`T_{(t^{-1})^* y}(\omega(g) P^S f)` on the image of the vacuum projection $`P^S` above a set $`S`
of finite places.

## Main results

* {forward}`TauCeti.IsotropicSplitting.IsMixedLaw.apply_dataWeilRep_dataHeisenbergRep_adelicFramesAt`:
  $`T_{(t^{-1})^* \xi}(\omega(g) \varrho(F(a, b, w)) f) = \beta_1(\xi + (\xi + a), b) \cdot \varrho(w) T_{(t^{-1})\cdot(\xi + a)}(\omega(g) f)`.
* {forward}`TauCeti.IsotropicSplitting.IsMixedLaw.apply_dataWeilRep_dataHeisenbergRep_finVec_finFrameVector`:
  the same law at the finite frame vectors $`F_f(a, w, b)`.
* {forward}`TauCeti.IsotropicSplitting.IsMixedLaw.apply_dataWeilRep_finHeisenbergOp_finFrameVector`:
  the same law for the finite Heisenberg operators $`\varrho_f(F_f(a, w, b))` when
  {forward_lean}`a* b + b* a = 0`.
* {forward}`TauCeti.IsotropicSplitting.IsAdapted.apply_dataWeilRep_projOn_eq_smul`: for $`g` adapted
  to $`t`, the law at the finite frame vectors integral above $`S \cup \operatorname{conj}(S)`
  evaluated on the image of $`P^S`.
* {forward}`TauCeti.IsotropicSplitting.IsAdapted.apply_dataWeilRep_projOn_eq_ite`: for $`g` adapted
  to $`t`, $`T_{(t^{-1})^* y}(\omega(g) P^S f)` is $`0` unless $`\alpha^{-1} y_f` is integral at
  every place of $`S \cup \operatorname{conj}(S)`, and then it is
  $`P^S_{V_0} T_{(t^{-1})^*(y - \operatorname{finVec}(e_{S \cup \operatorname{conj}(S)} \alpha^{-1} y_f))}(\omega(g) P^S f)`.

## References

Ported from the source's mixed-law lemma for the adelic frame vectors in
[src/Lib/Weil/MixedModel/RealTheta.lean][RealTheta] and from the source's mixed-law lemma for the
finite frame vectors ([its lemma][ZeroTerm-435] in the source's namespace
New.Space.Splitting.IsMixedLaw) and the source's vacuum projection lemma for adapted elements in
[src/Lib/Weil/MixedModel/ZeroTerm.lean][ZeroTerm] of
https://github.com/leanprover-community/riemann-hypothesis at commit
[bc0e48a9c6][riemannhypothesis-bc0e48a] (Apache 2.0, descended from
https://github.com/lsernau/grh-lean). The source states the vacuum projection law at finite points
$`y = \operatorname{finVec}(x)`; here $`y` is any adelic vector.

[RealTheta]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/Lib/Weil/MixedModel/RealTheta.lean
[ZeroTerm]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/Lib/Weil/MixedModel/ZeroTerm.lean
[ZeroTerm-435]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/Lib/Weil/MixedModel/ZeroTerm.lean#L435
[riemannhypothesis-bc0e48a]: https://github.com/leanprover-community/riemann-hypothesis/tree/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum
open Matrix NumberField TauCeti.GlobalNumberFields
open scoped NumberField NumberField.AdeleRing

namespace TauCeti

namespace IsotropicSplitting

open WeilData

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n n₀ p : Type*} [Fintype n]
  [DecidableEq n] [Fintype n₀] [DecidableEq n₀] [Fintype p] [DecidableEq p]
  {s : n → ℤˣ} {s₀ : n₀ → ℤˣ} {V : FramedHermitianSpace E s} {V₀ : FramedHermitianSpace E s₀}
  (D : IsotropicSplitting V.gram V₀.gram p)
  (g : adelicUnitaryGroup E s) (t : GL p (InfiniteAdeleRing E) × GL p 𝔸ᶠ[E])

variable {Φ : CMType E} (W : WeilData Φ) {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4)
  (h₇ : IsPrimitiveRoot ζ₇ 7)
  {T : ((p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E])) → W.spaceOfData s →L[ℂ] W.spaceOfData s₀}

include h₄ h₇ in
/-- *The mixed law in the frames seen from {lean}`g`*: if {lean}`T` has the mixed law of {lean}`D`,
then for the adelic frames $`F` of {lean}`D` seen from {lean}`g` and scaled by {lean}`t`,
$`T_{(t^{-1})^* \xi}(\omega(g) \varrho(F(a, b, w)) f) = \beta_1(\xi + (\xi + a), b) \cdot \varrho(w) T_{(t^{-1})\cdot(\xi + a)}(\omega(g) f)`.
-/
theorem IsMixedLaw.apply_dataWeilRep_dataHeisenbergRep_adelicFramesAt (hT : D.IsMixedLaw W T)
    (ξ a b : (p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E]))
    (w : (n₀ → InfiniteAdeleRing E) × (n₀ → 𝔸ᶠ[E])) (f : W.spaceOfData s) :
    T (((↑t.1⁻¹ : Matrix p p (InfiniteAdeleRing E))ᴴ, (↑t.2⁻¹ : Matrix p p 𝔸ᶠ[E])ᴴ).adelicMulVec ξ)
        (W.dataWeilRep s h₄ h₇ g (W.dataHeisenbergRep s ((D.adelicFramesAt g t).adelicMulVec
          (Sum.elim (Sum.elim a.1 b.1) w.1, Sum.elim (Sum.elim a.2 b.2) w.2)) f)) =
      adelicHeisenbergDatum p (W.j / 2) W.half_j_mem_skewAdjoint 1 (ξ + (ξ + a)) b •
        W.dataHeisenbergRep s₀ w (T (((↑t.1⁻¹ : Matrix p p (InfiniteAdeleRing E))ᴴ,
          (↑t.2⁻¹ : Matrix p p 𝔸ᶠ[E])ᴴ).adelicMulVec (ξ + a)) (W.dataWeilRep s h₄ h₇ g f)) := by
  rw [dataWeilRep_dataHeisenbergRep, smul_adelicMulVec_adelicFramesAt, (isMixedLaw_iff D W).1 hT,
    ← map_add, ← map_add, adelicHeisenbergDatum_adelicMulVec_conjTranspose_inv]

include h₄ h₇ in
/-- *The mixed law at finite frame vectors*: if {lean}`T` has the mixed law of {lean}`D`, then
$`T_{(t^{-1})^* \xi}(\omega(g) \varrho(\operatorname{finVec}(F_f(a, w, b))) f) = \beta_1(\xi + (\xi + \operatorname{finVec}(a)), \operatorname{finVec}(b)) \cdot \varrho(\operatorname{finVec}(w)) T_{(t^{-1})^*(\xi + \operatorname{finVec}(a))}(\omega(g) f)`,
for the finite frame vector $`F_f(a, w, b) = g^{-1} x^{-1}(l (t^{-1})^* a + k t b + \iota x_0 w)`.
-/
theorem IsMixedLaw.apply_dataWeilRep_dataHeisenbergRep_finVec_finFrameVector
    (hT : D.IsMixedLaw W T) (ξ : (p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E])) (a : p → 𝔸ᶠ[E])
    (w : n₀ → 𝔸ᶠ[E]) (b : p → 𝔸ᶠ[E]) (f : W.spaceOfData s) :
    T (((↑t.1⁻¹ : Matrix p p (InfiniteAdeleRing E))ᴴ, (↑t.2⁻¹ : Matrix p p 𝔸ᶠ[E])ᴴ).adelicMulVec ξ)
        (W.dataWeilRep s h₄ h₇ g
          (W.dataHeisenbergRep s (W.finVec (D.finFrameVector g t a w b)) f)) =
      adelicHeisenbergDatum p (W.j / 2) W.half_j_mem_skewAdjoint 1 (ξ + (ξ + W.finVec a))
          (W.finVec b) •
        W.dataHeisenbergRep s₀ (W.finVec w) (T (((↑t.1⁻¹ : Matrix p p (InfiniteAdeleRing E))ᴴ,
          (↑t.2⁻¹ : Matrix p p 𝔸ᶠ[E])ᴴ).adelicMulVec (ξ + W.finVec a))
            (W.dataWeilRep s h₄ h₇ g f)) := by
  rw [finVec_finFrameVector, hT.apply_dataWeilRep_dataHeisenbergRep_adelicFramesAt]

variable {D g t} in
include h₄ h₇ in
/-- *The mixed law at finite Heisenberg operators of frame vectors*: if {lean}`T` has the mixed law
of {lean}`D` and {lean}`a* b + b* a = 0`, then
$`T_{(t^{-1})^* \xi}(\omega(g) \varrho_f(F_f(a, w, b)) f) = \beta_1(\xi + (\xi + \operatorname{finVec}(a)), \operatorname{finVec}(b)) \cdot \varrho_f(w) T_{(t^{-1})^*(\xi + \operatorname{finVec}(a))}(\omega(g) f)`.
-/
theorem IsMixedLaw.apply_dataWeilRep_finHeisenbergOp_finFrameVector (hT : D.IsMixedLaw W T)
    (ξ : (p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E])) {a : p → 𝔸ᶠ[E]} (w : n₀ → 𝔸ᶠ[E])
    {b : p → 𝔸ᶠ[E]} (h : star a ⬝ᵥ b + star b ⬝ᵥ a = 0) (f : W.spaceOfData s) :
    T (((↑t.1⁻¹ : Matrix p p (InfiniteAdeleRing E))ᴴ, (↑t.2⁻¹ : Matrix p p 𝔸ᶠ[E])ᴴ).adelicMulVec ξ)
        (W.dataWeilRep s h₄ h₇ g (W.finHeisenbergOp s (D.finFrameVector g t a w b) f)) =
      adelicHeisenbergDatum p (W.j / 2) W.half_j_mem_skewAdjoint 1 (ξ + (ξ + W.finVec a))
          (W.finVec b) •
        W.finHeisenbergOp s₀ w (T (((↑t.1⁻¹ : Matrix p p (InfiniteAdeleRing E))ᴴ,
          (↑t.2⁻¹ : Matrix p p 𝔸ᶠ[E])ᴴ).adelicMulVec (ξ + W.finVec a))
            (W.dataWeilRep s h₄ h₇ g f)) := by
  rw [finHeisenbergOp_apply, map_smul, map_smul,
    hT.apply_dataWeilRep_dataHeisenbergRep_finVec_finFrameVector, semichar_finFrameVector W w h,
    finHeisenbergOp_apply, smul_comm]

variable {D g t} in
include h₄ h₇ in
/-- For {lean}`g` adapted to {lean}`t` and {lean}`T` with the mixed law of {lean}`D`, translating
$`P^S f` by a finite frame vector $`F_f(e_U a, e_U w, e_U b)` with parts integral above
$`U = S \cup \operatorname{conj}(S)` and $`(e_U a)^* (e_U b) + (e_U b)^* (e_U a) = 0` gives
$`T_{(t^{-1})^* \xi}(\omega(g) P^S f) = \beta_1(\xi + (\xi + \operatorname{finVec}(e_U a)), \operatorname{finVec}(e_U b)) \cdot \varrho_f(e_U w) T_{(t^{-1})^*(\xi + \operatorname{finVec}(e_U a))}(\omega(g) P^S f)`.
-/
theorem IsAdapted.apply_dataWeilRep_projOn_eq_smul (hg : D.IsAdapted g t) (hT : D.IsMixedLaw W T)
    {S : Set (HeightOneSpectrum (𝓞 E))} (ξ : (p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E]))
    {a : p → 𝔸ᶠ[E]} {w : n₀ → 𝔸ᶠ[E]} {b : p → 𝔸ᶠ[E]}
    (ha : a ∈ integralBox (S ∪ conjPlace ⁻¹' S)) (hw : w ∈ integralBox (S ∪ conjPlace ⁻¹' S))
    (hb : b ∈ integralBox (S ∪ conjPlace ⁻¹' S))
    (h : star (projectPlaces (S ∪ conjPlace ⁻¹' S) a) ⬝ᵥ projectPlaces (S ∪ conjPlace ⁻¹' S) b +
      star (projectPlaces (S ∪ conjPlace ⁻¹' S) b) ⬝ᵥ projectPlaces (S ∪ conjPlace ⁻¹' S) a = 0)
    (f : W.spaceOfData s) :
    T (((↑t.1⁻¹ : Matrix p p (InfiniteAdeleRing E))ᴴ, (↑t.2⁻¹ : Matrix p p 𝔸ᶠ[E])ᴴ).adelicMulVec ξ)
        (W.dataWeilRep s h₄ h₇ g (W.projOn s S f)) =
      adelicHeisenbergDatum p (W.j / 2) W.half_j_mem_skewAdjoint 1
          (ξ + (ξ + W.finVec (projectPlaces (S ∪ conjPlace ⁻¹' S) a)))
          (W.finVec (projectPlaces (S ∪ conjPlace ⁻¹' S) b)) •
        W.finHeisenbergOp s₀ (projectPlaces (S ∪ conjPlace ⁻¹' S) w)
          (T (((↑t.1⁻¹ : Matrix p p (InfiniteAdeleRing E))ᴴ,
            (↑t.2⁻¹ : Matrix p p 𝔸ᶠ[E])ᴴ).adelicMulVec
              (ξ + W.finVec (projectPlaces (S ∪ conjPlace ⁻¹' S) a)))
            (W.dataWeilRep s h₄ h₇ g (W.projOn s S f))) := by
  rw [← hT.apply_dataWeilRep_finHeisenbergOp_finFrameVector W h₄ h₇ ξ _ h,
    hg.finHeisenbergOp_finFrameVector_projOn W ha hw hb]

variable {D g t} in
include h₄ h₇ in
open scoped Classical in
/-- *The mixed law on vacua above {lean}`S`*: let {lean}`T` have the mixed law of {lean}`D`,
{lean}`g` be adapted to {lean}`t`, and {lean}`S` be a set of finite places. For
$`y \in \mathbb{A}^p`, the value $`T_{(t^{-1})^* y}(\omega(g) P^S f)` vanishes unless
$`\alpha^{-1} y_f` is integral at every place of $`S \cup \operatorname{conj}(S)`, and then it is
$`P^S_{V_0} T_{(t^{-1})^*(y - \operatorname{finVec}(e_{S \cup \operatorname{conj}(S)} \alpha^{-1} y_f))}(\omega(g) P^S f)`.
-/
theorem IsAdapted.apply_dataWeilRep_projOn_eq_ite (hg : D.IsAdapted g t)
    (hT : D.IsMixedLaw W T) (S : Set (HeightOneSpectrum (𝓞 E)))
    (y : (p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E])) (f : W.spaceOfData s) :
    T (((↑t.1⁻¹ : Matrix p p (InfiniteAdeleRing E))ᴴ, (↑t.2⁻¹ : Matrix p p 𝔸ᶠ[E])ᴴ).adelicMulVec y)
        (W.dataWeilRep s h₄ h₇ g (W.projOn s S f)) =
      if W.α⁻¹ • y.2 ∈ integralBox (S ∪ conjPlace ⁻¹' S) then
        W.projOn s₀ S (T (((↑t.1⁻¹ : Matrix p p (InfiniteAdeleRing E))ᴴ,
          (↑t.2⁻¹ : Matrix p p 𝔸ᶠ[E])ᴴ).adelicMulVec
            (y - W.finVec (projectPlaces (S ∪ conjPlace ⁻¹' S) (W.α⁻¹ • y.2))))
              (W.dataWeilRep s h₄ h₇ g (W.projOn s S f)))
      else 0 := by
  split_ifs with hx
  · -- Translating by `F_f(-e x, e z, 0)`, `x = α⁻¹ y_f`, removes the part of `x` above
    -- `U = S ∪ conj S` and acts on the value by `ϱ_f(e z)`; the mean over `z ∈ Ô^{n₀}` is
    -- `P^S_{V₀}`.
    refine (W.map_projOn_eq_const (.id ℂ _) fun z hz ↦ ?_).symm
    rw [hg.apply_dataWeilRep_projOn_eq_smul W h₄ h₇ hT y (neg_mem hx)
      ((coe_integralBox_inter_coe_integralBox_compl _).ge hz).1 (zero_mem _) (by simp)]
    simp [sub_eq_add_neg]
  · -- Translating by `F_f(0, 0, e z)` multiplies the value by `ψ₀((e z)* x)`; if the value were
    -- not `0`, these characters would be trivial on `Ô^p` and `x` integral above `U`.
    by_contra h_ne
    refine hx ((mem_integralBox_iff_projectPlaces_mem_piIntegralAdeles _ _).2
      ((W.forall_selfDualAddChar_star_dotProduct_eq_one_iff _).1 fun z hz ↦ ?_))
    have h := hg.apply_dataWeilRep_projOn_eq_smul W h₄ h₇ hT (S := S) y (zero_mem _) (zero_mem _)
      ((coe_integralBox_inter_coe_integralBox_compl _).ge hz).1 (by simp) f
    rw [projectPlaces_zero, projectPlaces_zero, finVec_zero, add_zero,
      adelicHeisenbergDatum_add_self_finVec, finHeisenbergOp_zero,
      ContinuousLinearMap.id_apply] at h
    have h_one := Circle.coe_eq_one.1
      (smul_left_injective ℂ h_ne (h.symm.trans (one_smul ℂ _).symm))
    rw [← star_dotProduct_projectPlaces] at h_one
    rw [← star_star z, star_dotProduct_star, selfDualAddChar_star, AddChar.map_neg_eq_inv,
      h_one, inv_one]

end IsotropicSplitting

end TauCeti
