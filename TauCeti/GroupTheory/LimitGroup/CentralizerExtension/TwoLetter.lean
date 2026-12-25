/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.LimitGroup.CentralizerExtension.Basic
public import TauCeti.GroupTheory.LimitGroup.ResiduallyFree
import Mathlib.Tactic.Group
import TauCeti.GroupTheory.Coprod.Basic
import TauCeti.GroupTheory.Coprod.Centralizer
import TauCeti.GroupTheory.HNNExtension.Double
import TauCeti.GroupTheory.HNNExtension.FreeFactor
import TauCeti.GroupTheory.HNNExtension.Map
import TauCeti.GroupTheory.LimitGroup.CentralizerExtension.HNN
import TauCeti.GroupTheory.LimitGroup.TwoGenerator
import TauCeti.GroupTheory.PushoutI.FreeFactor
import scripts.DocRoles

set_option doc.verso true

/-!
# A free letter in two extensions of centralizers

Let $`G` be a fully residually free group and $`\rho`, $`\delta` two elements of $`G` that do not
commute. Extend the centralizer of $`\rho` by a letter $`s`, and then the centralizer of $`\delta`
in $`G(\rho, s)` by a letter $`u`. The product $`s u` is free over $`G`: the homomorphism
$`G[z] \to G(\rho, s)(\delta, u)` sending the variable $`z` to $`s u` is injective
({forward (full := TauCeti.LimitGroup.CentralizerExt.twoLetterHom_injective)}`CentralizerExt.twoLetterHom_injective`).
Its image is therefore a free product of $`G` with $`\langle s u\rangle`, and it contains the second
copy $`(s u)^{-1} G (s u)` of $`G`, in which $`\rho` becomes
$`(s u)^{-1} \rho (s u) = u^{-1} \rho u` since $`s` commutes with $`\rho`; this is the device by
which Kharlampovich and Myasnikov replace, one atom at a time, a solution of a quadratic equation by
a generic one. The same holds when the two centralizers are extended by free abelian groups
$`\mathbb{Z}^m` and $`\mathbb{Z}^n` of higher rank, for the product $`s_i u_j` of any letter $`s_i`
of the first and any letter $`u_j` of the second extension.

The second letter extends the full centralizer of $`\delta` in $`G(\rho, s)`, as an extension of a
centralizer of that group must. It is larger than $`C_G(\delta)` when $`\delta` is conjugate into
$`C_G(\rho)`; in \[VAR-I\] the second letter extends $`C_G(\delta)` and that case is excluded by an
assumption on the conjugates of $`C_G(\delta)`, which is not needed here. The only input from full
residual freeness is that the centralizers of $`\rho` and $`\delta` generate their free product
({name (full := TauCeti.LimitGroup.IsFullyResiduallyFree.coprodLift_subtype_centralizer_injective)}`IsFullyResiduallyFree.coprodLift_subtype_centralizer_injective`,
\[VAR-I\] Lemma 21), and the injectivity holds for every group with that property
({forward (full := TauCeti.LimitGroup.CentralizerExt.twoLetterHom_injective_of_injective)}`CentralizerExt.twoLetterHom_injective_of_injective`).

## Main definitions

* {forward_lean}`TauCeti.LimitGroup.CentralizerExt.twoLetterHom ρ δ i j`: the homomorphism
  from $`G[z]` to $`G(\rho, s)(\delta, u)` over $`G` sending $`z` to $`s_i u_j`.

## Main results

* {forward}`TauCeti.LimitGroup.CentralizerExt.twoLetterHom_conj_inv_apply`: for $`g` commuting with
  $`\rho`, the image of $`z^{-1} g z` is $`(s_i u_j)^{-1} g (s_i u_j) = u_j^{-1} g u_j`.
* {forward}`TauCeti.LimitGroup.CentralizerExt.twoLetterHom_injective_of_injective`: if the
  centralizers of $`\rho` and $`\delta` generate their free product in $`G`, the homomorphism
  $`\operatorname{twoLetterHom}(\rho, \delta, i, j)` is injective.
* {forward}`TauCeti.LimitGroup.CentralizerExt.twoLetterHom_injective`: if $`\rho` and $`\delta` do
  not commute in the fully residually free group $`G`, the homomorphism
  $`\operatorname{twoLetterHom}(\rho, \delta, i, j)` is injective.

## References

* \[VAR-I\] O. Kharlampovich, A. Myasnikov, *Irreducible affine varieties over a free group. I:
  Irreducibility of quadratic equations and Nullstellensatz*, J. Algebra 200 (1998), §5,
  Propositions 10–12 and Lemma 21.
-/

public section

open Monoid.Coprod Subgroup TauCeti.GroupAlgGeom

universe u

namespace TauCeti.LimitGroup

namespace CentralizerExt

variable {G : Type u} [Group G] {m n : ℕ}

/-- The homomorphism $`G[z] \to G(\rho, s)(\delta, u)` over {lean}`G` sending the variable $`z` to
$`s_i u_j`, where $`G(\rho, s)` extends the centralizer of {lean}`ρ` by $`\mathbb{Z}^m` with new
letters $`s_0, \ldots, s_{m-1}` and $`G(\rho, s)(\delta, u)` extends the centralizer of {lean}`δ` in
$`G(\rho, s)` by $`\mathbb{Z}^n` with new letters $`u_0, \ldots, u_{n-1}`. -/
def twoLetterHom (ρ δ : G) (i : Fin m) (j : Fin n) :
    GX G Unit →* CentralizerExt (of δ : CentralizerExt ρ m) n :=
  eval (of.comp of) fun _ => of (t i) * t j

theorem twoLetterHom_def (ρ δ : G) (i : Fin m) (j : Fin n) :
    twoLetterHom ρ δ i j = eval (of.comp of) fun _ => of (t i) * t j :=
  (rfl)

@[simp]
theorem twoLetterHom_comp_inl (ρ δ : G) (i : Fin m) (j : Fin n) :
    (twoLetterHom ρ δ i j).comp inl = of.comp of :=
  eval_comp_inl ..

@[simp]
theorem twoLetterHom_comp_inr (ρ δ : G) (i : Fin m) (j : Fin n) :
    (twoLetterHom ρ δ i j).comp inr = FreeGroup.lift fun _ => of (t i) * t j :=
  eval_comp_inr ..

@[simp]
theorem twoLetterHom_inl (ρ δ : G) (i : Fin m) (j : Fin n) (g : G) :
    twoLetterHom ρ δ i j (inl g) = of (of g) := by
  simp [twoLetterHom]

@[simp]
theorem twoLetterHom_inr_of (ρ δ : G) (i : Fin m) (j : Fin n) (x : Unit) :
    twoLetterHom ρ δ i j (inr (FreeGroup.of x)) = of (t i) * t j := by
  simp [twoLetterHom]

/-- For {lean}`g` commuting with {lean}`ρ`, for instance $`g = \rho`, the image of the conjugate
$`z^{-1} g z` is $`(s_i u_j)^{-1} g (s_i u_j) = u_j^{-1} g u_j`: the letter $`s_i` commutes with
{lean}`g`. -/
@[simp]
theorem twoLetterHom_conj_inv_apply (ρ δ : G) (i : Fin m) (j : Fin n) {g : G}
    (hg : Commute g ρ) :
    twoLetterHom ρ δ i j ((inr (FreeGroup.of ()))⁻¹ * inl g * inr (FreeGroup.of ())) =
      (t j)⁻¹ * of (of g) * t j := by
  have hc : Commute (of (of g) : CentralizerExt (of δ : CentralizerExt ρ m) n) (of (t i)) :=
    (commute_of_t (mem_centralizer_singleton_iff.2 hg) i).map of
  simp only [map_mul, map_inv, twoLetterHom_inl, twoLetterHom_inr_of]
  calc (of (t i) * t j)⁻¹ * of (of g) * (of (t i) * t j)
      = (t j)⁻¹ * ((of (t i))⁻¹ * (of (of g) * of (t i))) * t j := by group
    _ = (t j)⁻¹ * of (of g) * t j := by rw [hc.eq, inv_mul_cancel_left]

/-- `simp` computes the image of the conjugate `z⁻¹ ρ z`. -/
example (ρ δ : G) (i : Fin m) (j : Fin n) :
    twoLetterHom ρ δ i j ((inr (FreeGroup.of ()))⁻¹ * inl ρ * inr (FreeGroup.of ())) =
      (t j)⁻¹ * of (of ρ) * t j := by
  simp

/-! ### Injectivity

Write $`C = C_G(\rho)`, $`Q = C_G(\delta)` and $`K = G(\rho, s)`. The homomorphism $`\theta` from
$`G * Q` to $`K` that is the inclusion on $`G` and $`q \mapsto s q s^{-1}` on $`Q` is injective when
$`C` and $`Q` generate their free product in $`G` (\[VAR-I\] Lemma 21): $`G * Q` is the amalgam
$`G *_C (C * Q)` ({name}`Monoid.PushoutI.freeFactorEquiv`), which embeds in the double $`G *_C G`
({name}`Monoid.PushoutI.freeFactorToDouble_injective`), and the double embeds in $`K`. In $`G * Q`
the centralizer of $`\delta` in the free factor $`Q` is that factor, and the centralizer of
$`\delta \in G` is the copy of $`Q` in $`G` ({name}`Monoid.Coprod.centralizer_inr_eq_map`,
{name}`Monoid.Coprod.centralizer_inl_eq_map`); this needs $`\delta \ne 1`, and for $`\delta = 1` the
hypothesis forces $`G = 1`, where {forward}`twoLetterHom` is $`\mathbb{Z} \to \mathbb{Z}^2`,
$`z \mapsto (1, 1)`. The HNN extension of $`G * Q` along
$`\operatorname{inr}(q) \mapsto \operatorname{inl}(q)`, with relations $`t q t^{-1} = q` from the
free factor to $`G`, is $`G[z]` with $`t = z^{-1}` ({name}`HNNExtension.equivCoprodFreeGroup`).
After $`\theta`, the identification $`\operatorname{inr}(q) \mapsto \operatorname{inl}(q)` becomes
$`x \mapsto s^{-1} x s` from the image $`s q s^{-1}` of the free factor to the image $`q` of $`G`,
so the HNN extension embeds in $`K(\theta \delta, \mathbb{Z}) = K(\delta, \mathbb{Z})` by $`\theta`
and $`t \mapsto (s u)^{-1}` ({name}`CentralizerExt.hnnLift_injective`). The composite
$`G[z] \to K(\delta, \mathbb{Z})` is $`\operatorname{twoLetterHom}(\rho, \delta, 0, 0)`.

For extensions by $`\mathbb{Z}^m` and $`\mathbb{Z}^n`, keeping the letters $`s_i` and $`u_j` and
killing the others is a homomorphism
$`G(\rho, \mathbb{Z}^m)(\delta, \mathbb{Z}^n) \to G(\rho, \mathbb{Z})(\delta, \mathbb{Z})` over $`G`
that carries $`\operatorname{twoLetterHom}(\rho, \delta, i, j)` to
$`\operatorname{twoLetterHom}(\rho, \delta, 0, 0)`, so injectivity reduces to the rank-one case. -/

section Injective

open Monoid.PushoutI

variable (ρ δ : G)

/-- The homomorphism $`\theta` from $`G * C_G(\delta)` to $`G(\rho, s)` that is the inclusion on
{lean}`G` and $`q \mapsto s q s^{-1}` on $`C_G(\delta)`. -/
private noncomputable def baseHom : G ∗ centralizer {δ} →* CentralizerExt ρ 1 :=
  (equivHNNExtension (u := ρ)).symm.toMonoidHom.comp <| (HNNExtension.ofDouble _).comp <|
    (freeFactorToDouble (centralizer {ρ}).subtype (centralizer {δ}).subtype).comp
      (freeFactorEquiv (centralizer {ρ}).subtype).symm.toMonoidHom

private theorem baseHom_inl (g : G) : baseHom ρ δ (inl g) = of g := by
  simp [baseHom]

private theorem baseHom_inr (q : centralizer {δ}) :
    baseHom ρ δ (inr q) = t 0 * of (q : G) * (t 0)⁻¹ := by
  simp [baseHom]

private theorem baseHom_injective
    (hinj : Function.Injective (Monoid.Coprod.lift (centralizer {ρ}).subtype
      (centralizer {δ}).subtype)) :
    Function.Injective (baseHom ρ δ) :=
  (equivHNNExtension (u := ρ)).symm.injective.comp <| (HNNExtension.ofDouble_injective _).comp <|
    (freeFactorToDouble_injective hinj).comp (freeFactorEquiv _).symm.injective

/-- The element {lean}`δ` of its centralizer $`C_G(\delta)`. -/
private abbrev deltaQ : centralizer {δ} :=
  ⟨δ, mem_centralizer_singleton_iff.2 (.refl δ)⟩

variable {δ}

/-- For $`\delta \ne 1`, the centralizer in the free product $`G * C_G(\delta)` of the copy
$`\operatorname{inr}(\delta)` of {lean}`δ` in the free factor $`C_G(\delta)` is that free factor. -/
private theorem centralizer_inr_deltaQ (hδ : δ ≠ 1) :
    centralizer {(inr (deltaQ δ) : G ∗ centralizer {δ})} =
      (inr : centralizer {δ} →* G ∗ centralizer {δ}).range := by
  rw [centralizer_inr_eq_map fun h => hδ (congrArg Subtype.val h), MonoidHom.range_eq_map]
  -- Every element of `C_G(δ)` commutes with `δ`.
  exact congrArg _ <| eq_top_iff.2 fun (q : centralizer {δ}) _ =>
    mem_centralizer_singleton_iff.2 (Subtype.ext (mem_centralizer_singleton_iff.1 q.property))

/-- For $`\delta \ne 1`, the centralizer in the free product $`G * C_G(\delta)` of the copy
{lean}`(inl δ : G ∗ centralizer {δ})` of {lean}`δ` in {lean}`G` is the copy of $`C_G(\delta)` in
{lean}`G`. -/
private theorem centralizer_inl_delta (hδ : δ ≠ 1) :
    centralizer {(inl δ : G ∗ centralizer {δ})} = (inl.comp (centralizer {δ}).subtype).range := by
  rw [centralizer_inl_eq_map hδ, MonoidHom.range_comp, range_subtype]

/-- For $`\delta \ne 1`, the isomorphism $`\operatorname{inr}(q) \mapsto \operatorname{inl}(q)` from
the centralizer of $`\operatorname{inr}(\delta)` in $`G * C_G(\delta)`, which is the free factor
$`C_G(\delta)`, onto the centralizer of {lean}`(inl δ : G ∗ centralizer {δ})` in $`G * C_G(\delta)`,
which is the copy of $`C_G(\delta)` in {lean}`G`. -/
private noncomputable def hnnEquiv (hδ : δ ≠ 1) :
    centralizer {(inr (deltaQ δ) : G ∗ centralizer {δ})} ≃*
      centralizer {(inl δ : G ∗ centralizer {δ})} :=
  (MulEquiv.subgroupCongr (centralizer_inr_deltaQ hδ)).trans <|
    (MonoidHom.rangeEquivRange _ (inl.comp (centralizer {δ}).subtype)
      (MonoidHom.ker_eq_ker_of_injective inr_injective
        (inl_injective.comp (centralizer {δ}).subtype_injective))).trans
      (MulEquiv.subgroupCongr (centralizer_inl_delta hδ).symm)

/-- {name}`hnnEquiv` sends {lean}`(inr q : G ∗ centralizer {δ})` to
{lean}`(inl (q : G) : G ∗ centralizer {δ})`. -/
private theorem coe_hnnEquiv_inr (hδ : δ ≠ 1) (q : centralizer {δ})
    (hq : inr q ∈ centralizer {(inr (deltaQ δ) : G ∗ centralizer {δ})}) :
    (hnnEquiv hδ ⟨inr q, hq⟩ : G ∗ centralizer {δ}) = inl (q : G) := by
  -- In the range of `inr`, the element `inr q` is `inr.rangeRestrict q`.
  have h : MulEquiv.subgroupCongr (centralizer_inr_deltaQ hδ) ⟨inr q, hq⟩ =
      (inr : centralizer {δ} →* G ∗ centralizer {δ}).rangeRestrict q :=
    Subtype.ext (by simp)
  simp [hnnEquiv, h]

/-- After {name}`baseHom`, the identification of the two copies of $`C_G(\delta)` is
$`x \mapsto s^{-1} x s`. -/
private theorem baseHom_hnnEquiv (hδ : δ ≠ 1)
    (a : centralizer {(inr (deltaQ δ) : G ∗ centralizer {δ})}) :
    baseHom ρ δ (hnnEquiv hδ a) = (t 0)⁻¹ * baseHom ρ δ a * t 0 := by
  obtain ⟨_, ha⟩ := a
  obtain ⟨q, rfl⟩ := (centralizer_inr_deltaQ hδ).le ha
  rw [coe_hnnEquiv_inr, Subgroup.coe_mk, baseHom_inl, baseHom_inr]
  group

/-- The homomorphism from $`G[z]` to the HNN extension of $`G * C_G(\delta)` along {name}`hnnEquiv`,
with stable letter {name}`t`, that is the inclusion on {lean}`G` and sends $`z` to $`t^{-1}`. -/
private noncomputable def toHNN (hδ : δ ≠ 1) :
    GX G Unit →* HNNExtension (G ∗ centralizer {δ}) _ _ (hnnEquiv hδ) :=
  (HNNExtension.map (.id _) (by rw [comap_id, centralizer_inr_deltaQ hδ])
    fun a => by
      obtain ⟨q, rfl⟩ := (inr : centralizer {δ} →* G ∗ centralizer {δ}).rangeRestrict_surjective a
      simp [coe_hnnEquiv_inr]).comp
      (HNNExtension.equivCoprodFreeGroup (centralizer {δ}).subtype_injective).symm.toMonoidHom

private theorem toHNN_injective (hδ : δ ≠ 1) : Function.Injective (toHNN hδ) :=
  (HNNExtension.map_injective Function.injective_id
    (by rw [comap_id, centralizer_inr_deltaQ hδ]) (by rw [comap_id, centralizer_inl_delta hδ])).comp
    (HNNExtension.equivCoprodFreeGroup _).symm.injective

end Injective

/-- Over the trivial group, {lean}`twoLetterHom ρ δ (0 : Fin 1) (0 : Fin 1)` is the homomorphism
$`\mathbb{Z} \to \mathbb{Z}^2`, $`z \mapsto (1, 1)`, which is injective. -/
private theorem twoLetterHom_zero_injective_of_subsingleton [Subsingleton G] (ρ δ : G) :
    Function.Injective (twoLetterHom ρ δ (0 : Fin 1) (0 : Fin 1)) := by
  -- The homomorphism `G(ρ, s)(δ, u) →* ⟨z⟩` sending `u` to `z` and killing `G(ρ, s)` is a left
  -- inverse of `twoLetterHom` on `⟨z⟩`, which is all of `G[z]`.
  let ψ : CentralizerExt (of δ : CentralizerExt ρ 1) 1 →* FreeGroup Unit :=
    lift 1 (fun _ => FreeGroup.of ()) (fun _ _ => .refl _) fun _ _ _ => .one_left _
  have hψ : ψ.comp ((twoLetterHom ρ δ 0 0).comp inr) = .id _ :=
    FreeGroup.ext_hom _ _ fun _ => by simp [ψ]
  exact (Function.Injective.of_comp_iff' _ inr_bijective).1
    (Function.LeftInverse.injective (DFunLike.congr_fun hψ))

/-- The rank-one case of {forward}`twoLetterHom_injective_of_injective`. -/
private theorem twoLetterHom_zero_injective_of_injective {ρ δ : G}
    (hinj : Function.Injective (Monoid.Coprod.lift (centralizer {ρ}).subtype
      (centralizer {δ}).subtype)) :
    Function.Injective (twoLetterHom ρ δ (0 : Fin 1) (0 : Fin 1)) := by
  rcases eq_or_ne δ 1 with rfl | hδ
  · -- `C_G(ρ) ∗ G → G` is injective, so `C_G(ρ) = 1`; hence `ρ = 1` and `G = C_G(ρ)` is trivial.
    have h1 (g : G) (hg : g ∈ centralizer {ρ}) : g = 1 := by
      have h := @hinj (inl ⟨g, hg⟩) (inr ⟨g, mem_centralizer_singleton_iff.2 (.one_right g)⟩)
        (by simp)
      simpa using congrArg fst h
    have hρ := h1 ρ (mem_centralizer_singleton_iff.2 (.refl ρ))
    have : Subsingleton G := ⟨fun a b => by
      rw [h1 a (hρ ▸ mem_centralizer_singleton_iff.2 (.one_right a)),
        h1 b (hρ ▸ mem_centralizer_singleton_iff.2 (.one_right b))]⟩
    exact twoLetterHom_zero_injective_of_subsingleton ρ 1
  have hC : centralizer {baseHom ρ δ (inl δ)} = centralizer {(of δ : CentralizerExt ρ 1)} := by
    rw [baseHom_inl]
  -- `twoLetterHom` factors through the HNN extension of `G ∗ C_G(δ)`.
  have hsq : twoLetterHom ρ δ 0 0 = (CentralizerExt.congr hC).toMonoidHom.comp
      ((hnnLift (hnnEquiv hδ) (baseHom ρ δ) (t 0) (baseHom_hnnEquiv ρ hδ)).comp (toHNN hδ)) :=
    GX.ext_hom (fun g => by simp [toHNN, baseHom_inl]) fun _ => by simp [toHNN]
  rw [hsq, MonoidHom.coe_comp, MonoidHom.coe_comp]
  exact (CentralizerExt.congr hC).injective.comp <|
    (hnnLift_injective _ (coe_hnnEquiv_inr hδ _ _) (baseHom_injective ρ δ hinj) _).comp
      (toHNN_injective hδ)

/-- *The product of two new letters is free over the base.* If the centralizers of {lean}`ρ` and
{lean}`δ` generate their free product in {lean}`G`, the homomorphism
$`G[z] \to G(\rho, s)(\delta, u)`, $`z \mapsto s_i u_j`, is injective. -/
theorem twoLetterHom_injective_of_injective {ρ δ : G}
    (hinj : Function.Injective (Monoid.Coprod.lift (centralizer {ρ}).subtype
      (centralizer {δ}).subtype)) (i : Fin m) (j : Fin n) :
    Function.Injective (twoLetterHom ρ δ i j) := by
  -- Keep the letters `sᵢ` and `uⱼ` and kill the others: `t k ↦ t 0 ^ [k = i]`, then `[k = j]`.
  let r₁ : CentralizerExt ρ m →* CentralizerExt ρ 1 :=
    lift of (fun k => t 0 ^ Pi.single (M := fun _ => ℤ) i 1 k) (fun _ _ => .zpow_zpow_self ..)
      fun _ hc _ => (commute_of_t hc 0).zpow_right _
  have hr₁ (c : CentralizerExt ρ m) (hc : c ∈ centralizer {of δ}) :
      r₁ c ∈ centralizer {(of δ : CentralizerExt ρ 1)} :=
    mem_centralizer_singleton_iff.2 <| by
      simpa [r₁] using (mem_centralizer_singleton_iff.1 hc).map r₁
  let r : CentralizerExt (of δ : CentralizerExt ρ m) n →*
      CentralizerExt (of δ : CentralizerExt ρ 1) 1 :=
    lift (of.comp r₁) (fun k => t 0 ^ Pi.single (M := fun _ => ℤ) j 1 k)
      (fun _ _ => .zpow_zpow_self ..) fun c hc _ => (commute_of_t (hr₁ c hc) 0).zpow_right _
  have hr : r.comp (twoLetterHom ρ δ i j) = twoLetterHom ρ δ 0 0 :=
    GX.ext_hom (fun g => by simp [r, r₁]) fun _ => by simp [r, r₁]
  refine Function.Injective.of_comp (f := r) ?_
  rw [← MonoidHom.coe_comp, hr]
  exact twoLetterHom_zero_injective_of_injective hinj

/-- *The product of two new letters is free over the base* (\[VAR-I\] Proposition 12). If {lean}`ρ`
and {lean}`δ` do not commute in the fully residually free group {lean}`G`, the homomorphism
$`G[z] \to G(\rho, s)(\delta, u)`, $`z \mapsto s_i u_j`, is injective. -/
theorem twoLetterHom_injective (hG : IsFullyResiduallyFree G) {ρ δ : G} (h : ¬Commute ρ δ)
    (i : Fin m) (j : Fin n) : Function.Injective (twoLetterHom ρ δ i j) :=
  twoLetterHom_injective_of_injective (hG.coprodLift_subtype_centralizer_injective h) i j

/-- Let `F = F(a, b)` be the free group on `a` and `b`. Extend the centralizer of `a` in `F` by a
letter `s`, and then the centralizer of the image of `b` in `F(a, s)` by a letter `u`. The product
`s u` of the two new letters of `F(a, s)(b, u)` is free over `F`. -/
example : Function.Injective
    (twoLetterHom (FreeGroup.of (0 : Fin 2)) (FreeGroup.of 1) (0 : Fin 1) (0 : Fin 1)) :=
  twoLetterHom_injective isFullyResiduallyFree_of_isFreeGroup
    (fun h => absurd (FreeGroup.eq_of_commute_of_of h) (by decide)) 0 0

end CentralizerExt

end TauCeti.LimitGroup
