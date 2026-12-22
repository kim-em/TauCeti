/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Projective.Dimension
public import TauCeti.Algebra.Module.PseudoCoherent.TwoOutOfThree
import TauCeti.Algebra.Exact.Basic
import TauCeti.Algebra.Module.Equiv.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Modules of finite projective dimension

A module $`M` over a ring $`R` is _$`m`-fpd_ when it has a resolution
$`0 \to P_m \to \cdots \to P_1 \to P_0 \to M \to 0` of length at most $`m` by finitely generated
projective modules. Following Kedlaya–Liu, {forward}`TauCeti.Module.IsFPD` applied to $`R`, $`M` and
$`m` states this with a finite free resolution $`\cdots \to F_1 \to F_0 \to M \to 0`, exact
everywhere, whose $`m`-th syzygy is projective: the syzygy is $`M` itself when $`m = 0` and the
image of $`F_m \to F_{m-1}` otherwise. Cutting the resolution at that syzygy gives a finite
projective resolution of length $`m`. In particular every $`m`-fpd module is pseudocoherent.

The main result identifies the definition with Mathlib's projective dimension: $`M` is $`m`-fpd
exactly when it is pseudocoherent and the object {name}`ModuleCat.of` applied to $`R` and $`M`
satisfies {name}`CategoryTheory.HasProjectiveDimensionLE` with bound $`m`. The proof is dimension
shifting along $`0 \to \ker \varepsilon \to F_0 \to M \to 0`, and it shows that the
projectivity of the $`m`-th syzygy does not depend on the chosen resolution. From it, $`M` is
$`(m + 1)`-fpd exactly when the kernel of some, equivalently every, surjection onto $`M` from a
finitely generated projective module is $`m`-fpd.

## Main definitions

* {forward}`TauCeti.Module.IsFPD` applied to $`R`, $`M` and $`m`: $`M` has a finite free resolution,
  exact everywhere, whose $`m`-th syzygy is projective.

## Main results

* {forward}`TauCeti.Module.IsFPD.of_ringEquiv`: finite projective dimension transports along a
  semilinear equivalence over a ring isomorphism.
* {forward}`TauCeti.Module.IsFPD.isPseudoCoherentOver`: an $`m`-fpd module is pseudocoherent.
* {forward}`TauCeti.Module.IsFPD.zero_iff`: $`0`-fpd means finitely generated and projective.
* {forward}`TauCeti.Module.IsFPD.mono`: an $`m`-fpd module is $`m'`-fpd for every $`m' \ge m`.
* {forward}`TauCeti.Module.isFPD_iff_hasProjectiveDimensionLE`: $`M` is $`m`-fpd exactly when it is
  pseudocoherent of projective dimension at most $`m`.
* {forward}`TauCeti.Module.isFPD_iff_hasProjectiveDimensionLE_of_isCoherentRing`: over a coherent
  ring, a finitely presented module is $`m`-fpd exactly when its projective dimension is at most
  $`m`.
* {forward}`TauCeti.Module.IsFPD.succ_iff_ker`: for a surjection $`f` onto $`M` from a finitely
  generated projective module, $`M` is $`(m + 1)`-fpd exactly when $`\ker f` is $`m`-fpd.
* {forward}`TauCeti.Module.IsFPD.cokernel`: in a short exact sequence
  $`0 \to M_1 \to M \to M_2 \to 0` with $`M_1` $`m`-fpd and $`M` $`(m + 1)`-fpd, $`M_2` is
  $`(m + 1)`-fpd.
* {forward}`TauCeti.Module.IsFPD.trans`: when $`S` is a finitely generated projective $`R`-module,
  an $`m`-fpd $`S`-module is $`m`-fpd over $`R`.

## References

* K. S. Kedlaya and R. Liu, _Relative p-adic Hodge theory, II: Imperfect period rings_, §1.1,
  Definition 1.1.1.
-/

public section

namespace TauCeti.Module

open LinearMap CategoryTheory

universe u v w

section Definition

variable (R : Type u) (M : Type v) [Ring R] [AddCommGroup M] [Module R M]

/-- {lean}`M` is _{lean}`m`-fpd_ over {lean}`R`: it has a resolution
$`0 \to P_m \to \cdots \to P_0 \to M \to 0` of length at most {lean}`m` by finitely generated
projective modules (Kedlaya–Liu II, Definition 1.1.1). It is stated with a resolution
$`\cdots \to F_1 \to F_0 \to M \to 0` by finite free modules
$`F_i = \operatorname{Fin}(n(i)) \to R`, exact everywhere, whose {lean}`m`-th syzygy is projective:
{lean}`M` itself when $`m = 0`, and the image of $`d (m - 1) : F_m \to F_{m-1}` otherwise. -/
def IsFPD (m : ℕ) : Prop :=
  ∃ (n : ℕ → ℕ) (d : ∀ i, (Fin (n (i + 1)) → R) →ₗ[R] (Fin (n i) → R))
    (ε : (Fin (n 0) → R) →ₗ[R] M),
    Function.Surjective ε ∧ Function.Exact (d 0) ε ∧ (∀ i, Function.Exact (d (i + 1)) (d i)) ∧
      (m = 0 → Module.Projective R M) ∧ ∀ k : ℕ, m = k + 1 → Module.Projective R (range (d k))

/-- {lean}`M` is {lean}`m`-fpd over {lean}`R` if and only if it has a finite free resolution
$`\cdots \to (\operatorname{Fin}(n(1)) \to R) \to (\operatorname{Fin}(n(0)) \to R) \to M \to 0`,
exact everywhere, whose {lean}`m`-th syzygy is projective. -/
theorem isFPD_iff (m : ℕ) :
    IsFPD R M m ↔
      ∃ (n : ℕ → ℕ) (d : ∀ i, (Fin (n (i + 1)) → R) →ₗ[R] (Fin (n i) → R))
        (ε : (Fin (n 0) → R) →ₗ[R] M),
        Function.Surjective ε ∧ Function.Exact (d 0) ε ∧
          (∀ i, Function.Exact (d (i + 1)) (d i)) ∧
          (m = 0 → Module.Projective R M) ∧
          ∀ k : ℕ, m = k + 1 → Module.Projective R (range (d k)) :=
  Iff.rfl

end Definition

variable {R : Type u} {M : Type v} {N : Type w} [Ring R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] {m : ℕ}

namespace IsFPD

omit [Module R N] in
attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm in
/-- *Finite projective dimension transports along ring isomorphisms.* If {lean}`σ : R ≃+* S` and
$`e : M \to N` is a {lean}`σ`-semilinear equivalence, then {lean}`N` is {lean}`m`-fpd over {lean}`S`
when {lean}`M` is over {lean}`R`. -/
theorem of_ringEquiv {S : Type*} [Ring S] [Module S N] (σ : R ≃+* S)
    (e : M ≃ₛₗ[(σ : R →+* S)] N) (h : IsFPD R M m) : IsFPD S N m := by
  obtain ⟨n, d, ε, hε, h₀, hd, hM, hk⟩ := h
  -- Apply `σ` coordinatewise to the terms of the resolution.
  let c (k : ℕ) : (Fin k → R) ≃ₛₗ[(σ : R →+* S)] (Fin k → S) :=
    LinearEquiv.piCongrRightₛₗ fun _ ↦ σ.toSemilinearEquiv
  let d' (i : ℕ) := (c (n i)).toLinearMap ∘ₛₗ d i ∘ₛₗ (c (n (i + 1))).symm.toLinearMap
  have hrange (i : ℕ) : (range (d i)).map (c (n i)).toLinearMap = range (d' i) := by
    simp [d', range_comp]
  refine ⟨n, d', e.toLinearMap ∘ₛₗ ε ∘ₛₗ (c (n 0)).symm.toLinearMap, ?_,
    h₀.conj_semilinearEquiv _ _ _, fun i ↦ (hd i).conj_semilinearEquiv _ _ _,
    fun hm ↦ have := hM hm; .of_equiv e, fun k hk' ↦ ?_⟩
  · simpa using e.surjective.comp (hε.comp (c (n 0)).symm.surjective)
  · have := hk k hk'
    exact .of_equiv ((c (n k)).ofSubmodules _ _ (hrange k))

/-- Finite projective dimension is invariant under linear equivalence. -/
theorem of_equiv (e : M ≃ₗ[R] N) (h : IsFPD R M m) : IsFPD R N m :=
  of_ringEquiv (.refl R) e h

/-- *A module of finite projective dimension is pseudocoherent.* -/
theorem isPseudoCoherentOver (h : IsFPD R M m) : Huber.IsPseudoCoherentOver R M ⊤ := by
  obtain ⟨n, d, ε, hε, h₀, hd, -⟩ := h
  exact (Huber.isPseudoCoherentOver_iff R M ⊤).mpr ⟨n, d, ε, hε, fun _ ↦ h₀, fun i _ ↦ hd i⟩

/-- *$`0`-fpd means finitely generated and projective.* -/
@[simp]
theorem zero_iff : IsFPD R M 0 ↔ Module.Finite R M ∧ Module.Projective R M := by
  refine ⟨fun h ↦ ⟨h.isPseudoCoherentOver.finite, ?_⟩, fun ⟨_, hM⟩ ↦ ?_⟩
  · obtain ⟨-, -, -, -, -, -, hM, -⟩ := h
    exact hM rfl
  · obtain ⟨n, d, ε, hε, h₀, hd⟩ := (Huber.isPseudoCoherentOver_iff R M ⊤).mp .of_projective
    exact ⟨n, d, ε, hε, h₀ le_top, fun i ↦ hd i le_top, fun _ ↦ hM, fun _ h ↦ absurd h.symm
      (Nat.succ_ne_zero _)⟩

/-- *Finitely generated projective modules are $`0`-fpd.* -/
theorem of_projective [Module.Finite R M] [Module.Projective R M] : IsFPD R M 0 :=
  zero_iff.mpr ⟨‹_›, ‹_›⟩

/-- An {lean}`m`-fpd module is $`(m + 1)`-fpd, with the same resolution: if the {lean}`m`-th syzygy
is projective, the next syzygy is the kernel of a surjection onto it from a finite free module,
hence a direct summand of that free module. -/
private theorem succ (h : IsFPD R M m) : IsFPD R M (m + 1) := by
  obtain ⟨n, d, ε, hε, h₀, hd, hM, hk⟩ := h
  refine ⟨n, d, ε, hε, h₀, hd, fun h ↦ absurd h (Nat.succ_ne_zero _), fun k hk' ↦ ?_⟩
  obtain rfl := Nat.succ_injective hk'
  rcases m with _ | k
  · have := hM rfl
    have := ε.projective_ker_of_surjective hε
    exact .of_equiv' (LinearEquiv.ofEq _ _ (exact_iff.mp h₀))
  · have := hk k rfl
    have := (d k).rangeRestrict.projective_ker_of_surjective (d k).surjective_rangeRestrict
    exact .of_equiv' (LinearEquiv.ofEq (ker (d k).rangeRestrict) _
      (by rw [ker_rangeRestrict, exact_iff.mp (hd k)]))

/-- *An {lean}`m`-fpd module is {lean}`m'`-fpd for every $`m' \ge m`.* -/
theorem mono {m' : ℕ} (h : IsFPD R M m) (hm : m ≤ m') : IsFPD R M m' := by
  induction m', hm using Nat.le_induction with
  | base => exact h
  | succ _ _ ih => exact ih.succ

end IsFPD

/-! ### Comparison with projective dimension -/

section ProjectiveDimension

variable {R : Type u} [Ring R]

/-- *Finite projective dimension is pseudocoherence with bounded projective dimension.* A module
{lean}`M` is {lean}`m`-fpd exactly when it is pseudocoherent and
{lean}`HasProjectiveDimensionLE (ModuleCat.of R M) m`, that is, $`\operatorname{Ext}^i(M, -)`
vanishes for $`i > m`. -/
theorem isFPD_iff_hasProjectiveDimensionLE {M : Type u} [AddCommGroup M] [Module R M] {m : ℕ} :
    IsFPD R M m ↔
      Huber.IsPseudoCoherentOver R M ⊤ ∧ HasProjectiveDimensionLE (ModuleCat.of R M) m := by
  -- Along any exact finite free resolution, the projectivity clauses say exactly that the
  -- projective dimension is at most `m`.
  have key {n : ℕ → ℕ} {d : ∀ i, (Fin (n (i + 1)) → R) →ₗ[R] (Fin (n i) → R)}
      {ε : (Fin (n 0) → R) →ₗ[R] M} (hε : Function.Surjective ε) (h₀ : Function.Exact (d 0) ε)
      (hd : ∀ i, Function.Exact (d (i + 1)) (d i)) :
      ((m = 0 → Module.Projective R M) ∧ ∀ k : ℕ, m = k + 1 → Module.Projective R (range (d k)))
        ↔ HasProjectiveDimensionLE (ModuleCat.of R M) m := by
    rcases m with _ | k
    · rw [IsProjective.iff_projective, projective_iff_hasProjectiveDimensionLE_zero]
      exact ⟨fun h ↦ h.1 rfl, fun h ↦ ⟨fun _ ↦ h, fun k hk ↦ absurd hk.symm k.succ_ne_zero⟩⟩
    · rw [← projective_range_iff_hasProjectiveDimensionLE k (F := fun i ↦ Fin (n i) → R) hε h₀
        hd]
      exact ⟨fun h ↦ h.2 k rfl, fun h ↦ ⟨fun hk ↦ absurd hk k.succ_ne_zero,
        fun _ hk ↦ Nat.succ_injective hk ▸ h⟩⟩
  refine ⟨fun h ↦ ⟨h.isPseudoCoherentOver, ?_⟩, fun ⟨hM, hpd⟩ ↦ ?_⟩
  · obtain ⟨n, d, ε, hε, h₀, hd, hp⟩ := h
    exact (key hε h₀ hd).mp hp
  · obtain ⟨n, d, ε, hε, h₀, hd⟩ := (Huber.isPseudoCoherentOver_iff R M ⊤).mp hM
    exact ⟨n, d, ε, hε, h₀ le_top, fun i ↦ hd i le_top,
      (key hε (h₀ le_top) fun i ↦ hd i le_top).mpr hpd⟩

/-- *Over a coherent ring, finite projective dimension is bounded projective dimension.* A finitely
presented module over a coherent ring is {lean}`m`-fpd, that is, it has a resolution of length at
most {lean}`m` by finitely generated projective modules, exactly when its projective dimension is at
most {lean}`m`. -/
theorem isFPD_iff_hasProjectiveDimensionLE_of_isCoherentRing [IsCoherentRing R] {M : Type u}
    [AddCommGroup M] [Module R M] [Module.FinitePresentation R M] {m : ℕ} :
    IsFPD R M m ↔ HasProjectiveDimensionLE (ModuleCat.of R M) m := by
  rw [isFPD_iff_hasProjectiveDimensionLE,
    and_iff_right Huber.IsPseudoCoherentOver.of_isCoherentRing]

/-- {forward}`IsFPD.succ_iff_ker` for modules in the universe of the ring, through projective
dimension. -/
private theorem IsFPD.succ_iff_ker_aux {P M : Type u} [AddCommGroup P] [Module R P]
    [Module.Finite R P] [Module.Projective R P] [AddCommGroup M] [Module R M] {m : ℕ}
    {f : P →ₗ[R] M} (hf : Function.Surjective f) :
    IsFPD R M (m + 1) ↔ IsFPD R (ker f) m := by
  rw [isFPD_iff_hasProjectiveDimensionLE, isFPD_iff_hasProjectiveDimensionLE,
    hasProjectiveDimensionLE_succ_iff_ker hf]
  refine and_congr_left' ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · exact (top_add (1 : ℕ∞) ▸ h).ker_of_projective hf
  · exact Huber.IsPseudoCoherentOver.cokernel (ker f).injective_subtype (exact_subtype_ker_map f)
      hf (fun _ ↦ ENat.top_sub_one ▸ h) .of_projective

end ProjectiveDimension

namespace IsFPD

variable {R : Type u} {M : Type v} [Ring R] [AddCommGroup M] [Module R M] {m : ℕ}

/-- *Finite projective dimension one degree at a time.* For a surjection {lean}`f` onto {lean}`M`
from a finitely generated projective module, {lean}`M` is $`(m + 1)`-fpd exactly when $`\ker f` is
{lean}`m`-fpd. In particular the condition on $`\ker f` does not depend on {lean}`f`. -/
theorem succ_iff_ker {P : Type w} [AddCommGroup P] [Module R P] [Module.Finite R P]
    [Module.Projective R P] {f : P →ₗ[R] M} (hf : Function.Surjective f) :
    IsFPD R M (m + 1) ↔ IsFPD R (ker f) m := by
  -- Replace `P` by a quotient `P'` of a finite free module and `M` by `P' ⧸ ker (f ∘ e)`, which lie
  -- in the universe of `R`.
  obtain ⟨k, g, hg⟩ := Module.Finite.exists_fin' R P
  let e : ((Fin k → R) ⧸ ker g) ≃ₗ[R] P := g.quotKerEquivOfSurjective hg
  have : Module.Projective R ((Fin k → R) ⧸ ker g) := .of_equiv' e.symm
  let f' := f ∘ₗ e.toLinearMap
  have hf' : Function.Surjective f' := hf.comp e.surjective
  let eM : (((Fin k → R) ⧸ ker g) ⧸ ker f') ≃ₗ[R] M := f'.quotKerEquivOfSurjective hf'
  have hker : (ker f').map e.toLinearMap = ker f := by
    rw [ker_comp, Submodule.map_comap_eq_of_surjective e.surjective]
  let eK : ker (ker f').mkQ ≃ₗ[R] ker f :=
    (LinearEquiv.ofEq _ _ (Submodule.ker_mkQ _)).trans (e.ofSubmodules _ _ hker)
  rw [← (show _ ↔ IsFPD R M (m + 1) from ⟨of_equiv eM, of_equiv eM.symm⟩),
    ← (show _ ↔ IsFPD R (ker f) m from ⟨of_equiv eK, of_equiv eK.symm⟩)]
  exact succ_iff_ker_aux (Submodule.mkQ_surjective _)

/-- {forward}`IsFPD.cokernel` for a quotient $`P / N` of a module in the universe of the ring,
through projective dimension. -/
private theorem cokernel_aux {P : Type u} [AddCommGroup P] [Module R P] {N : Submodule R P}
    (hN : IsFPD R N m) (hP : IsFPD R P (m + 1)) : IsFPD R (P ⧸ N) (m + 1) := by
  have hK : IsFPD R (ker N.mkQ) m := hN.of_equiv (.ofEq _ _ N.ker_mkQ.symm)
  rw [isFPD_iff_hasProjectiveDimensionLE] at hK hP ⊢
  refine ⟨Huber.IsPseudoCoherentOver.cokernel N.injective_subtype (exact_subtype_mkQ N)
    N.mkQ_surjective (fun _ ↦ ENat.top_sub_one ▸ hN.isPseudoCoherentOver) hP.1, ?_⟩
  exact (N.mkQ.shortExact_shortComplexKer N.mkQ_surjective).hasProjectiveDimensionLT_X₃ (m + 1)
    hK.2 hP.2

/-- *A cokernel of {lean}`m`-fpd modules is $`(m + 1)`-fpd.* If $`0 \to M_1 \to M \to M_2 \to 0` is
exact, {lean}`M₁` is {lean}`m`-fpd and {lean}`M` is $`(m + 1)`-fpd, then {lean}`M₂` is
$`(m + 1)`-fpd (Kedlaya–Liu II, Lemma 1.1.5). -/
theorem cokernel {M₁ M₂ : Type*} [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂]
    [Module R M₂] {f : M₁ →ₗ[R] M} {g : M →ₗ[R] M₂} (hf : Function.Injective f)
    (hfg : Function.Exact f g) (hg : Function.Surjective g) (h₁ : IsFPD R M₁ m)
    (h : IsFPD R M (m + 1)) :
    IsFPD R M₂ (m + 1) := by
  -- Replace `M` by a quotient `P` of a finite free module, `M₁` by the submodule of `P`
  -- corresponding to `ker g`, and `M₂` by the quotient of `P` by it; all lie in the universe
  -- of `R`.
  have := h.isPseudoCoherentOver.finite
  obtain ⟨k, π, hπ⟩ := Module.Finite.exists_fin' R M
  let e : ((Fin k → R) ⧸ ker π) ≃ₗ[R] M := π.quotKerEquivOfSurjective hπ
  have hmap : ((ker g).comap e.toLinearMap).map e.toLinearMap = ker g :=
    Submodule.map_comap_eq_of_surjective e.surjective _
  let e₁ : M₁ ≃ₗ[R] (ker g).comap e.toLinearMap :=
    ((LinearEquiv.ofInjective f hf).trans (.ofEq _ _ (exact_iff.mp hfg).symm)).trans
      (e.ofSubmodules _ _ hmap).symm
  exact (cokernel_aux (h₁.of_equiv e₁) (h.of_equiv e.symm)).of_equiv
    ((Submodule.Quotient.equiv _ _ e hmap).trans (g.quotKerEquivOfSurjective hg))

/-! ### Restriction of scalars -/

section RestrictScalars

variable {S : Type w} [Ring S] [Module R S] [IsScalarTower R S S] [Module.Finite R S]
  [Module.Projective R S]

/-- {forward}`IsFPD.trans` for modules in the universe of {lean}`S`, where the kernels of
surjections from {forward_lean}`Fin k → S` live, by induction on the length. -/
private theorem trans_aux : ∀ (m : ℕ) {K : Type w} [AddCommGroup K] [Module R K] [Module S K]
    [IsScalarTower R S K], IsFPD S K m → IsFPD R K m
  | 0, K, _, _, _, _, h => by
    obtain ⟨_, _⟩ := zero_iff.mp h
    have : Module.Finite R K := .trans S K
    have : Module.Projective R K := .trans R S K
    exact of_projective
  | m + 1, K, _, _, _, _, h => by
    have := h.isPseudoCoherentOver.finite
    obtain ⟨k, π, hπ⟩ := Module.Finite.exists_fin' S K
    -- `Fin k → S` is finitely generated projective over `R`, and the kernel of `π` over `R` is
    -- `ker π` (`LinearMap.ker_restrictScalars` holds by `rfl`).
    have hK : IsFPD R (ker π) m := trans_aux m ((succ_iff_ker hπ).mp h)
    exact (succ_iff_ker (f := π.restrictScalars R) hπ).mpr hK

/-- *Finite projective dimension descends along a finite projective ring map.* If {lean}`S` is
finitely generated and projective as an {lean}`R`-module, every {lean}`m`-fpd {lean}`S`-module is
{lean}`m`-fpd over {lean}`R`: a resolution by finitely generated projective {lean}`S`-modules is one
by finitely generated projective {lean}`R`-modules. -/
theorem trans [Module S M] [IsScalarTower R S M] (h : IsFPD S M m) : IsFPD R M m := by
  -- Replace `M` by an equivalent quotient of `Sᵏ`, which lies in the universe of `S`.
  have := h.isPseudoCoherentOver.finite
  obtain ⟨k, π, hπ⟩ := Module.Finite.exists_fin' S M
  let e := π.quotKerEquivOfSurjective hπ
  exact (trans_aux m (h.of_equiv e.symm)).of_equiv (e.restrictScalars R)

end RestrictScalars

end IsFPD

end TauCeti.Module
