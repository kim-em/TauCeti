/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Frobenius.Basic
public import TauCeti.AlgebraicGeometry.IdealSheaf.Module
public import TauCeti.AlgebraicGeometry.IdealSheaf.Power
public import TauCeti.AlgebraicGeometry.Scheme.WittVector.Ideal.Basic
public import TauCeti.RingTheory.WittVector.BoundedTorsion
import scripts.DocRoles

set_option doc.verso true

/-!
# Witt ideal sheaves up to bounded torsion

Let $`X` be a scheme on which a prime $`p` vanishes. This file decides when Witt ideal sheaves agree
in the _isogeny category_, the Serre quotient of sheaves of abelian groups on $`X` by the sheaves of
bounded torsion ({name}`CategoryTheory.ObjectProperty.isBoundedTorsion`). For ideal sheaves
$`I \le J`, the inclusion $`WI \to WJ` of Witt ideal sheaves is an isomorphism up to bounded torsion
exactly when a uniform $`p`-power of every section of $`J` is a section of $`I`: some $`c` has
$`a^{p^c} \in I(U)` for every affine open $`U` and every $`a \in J(U)`. More precisely, a nonzero
natural number $`e` kills the cokernel of $`WI \to WJ` exactly when $`a^{p^k} \in I(U)` for all such
$`a`, where $`p^k` is the $`p`-part of $`e`. Taking $`I = 0`, the Witt ideal sheaf $`WJ` has bounded
torsion exactly when $`J` is nil of bounded exponent, and then restricting Witt vectors to the
closed subscheme $`V(J)` is an isomorphism $`WO_X \cong \iota_* WO_{V(J)}` up to bounded torsion.

Two consequences. Rational Witt vector sheaves do not see a nilpotent ideal sheaf: when the
nilradical of $`X` is nilpotent, as on a noetherian scheme, $`WO_X` and
$`\iota_* WO_{X_{\mathrm{red}}}` agree in the isogeny category. And for $`I \le J`, the Witt ideal
sheaves $`WI` and $`WJ` agree up to bounded torsion as soon as $`J` has a uniform $`p`-power inside
$`I`, as for two ideal sheaves with the same radical one of which contains a power of the other. In
particular $`W(I^n) \to WI` is an isomorphism up to bounded torsion for every $`n \ge 1`.

The proofs are sectionwise. The ring-level input is {name}`WittVector.forall_nsmul_mem_ideal_iff`:
in characteristic $`p`, $`e` carries $`W(J)` into $`W(I)` exactly when $`a^{p^k} \in I` for
$`a \in J`, read off the Teichmüller representatives, whose $`k`-th Witt coordinate after
multiplying by $`p^k` is $`a^{p^k}`. Over an arbitrary open $`U`, the sections of $`WI` are the Witt
vectors with coordinates in the kernel of $`\Gamma(X, U) \to \Gamma(V(I), \iota^{-1} U)`, that is,
in the sections {name}`AlgebraicGeometry.Scheme.IdealSheafData.sections` of $`I` over $`U`, which
are described through affine opens by
{name}`AlgebraicGeometry.Scheme.IdealSheafData.mem_sections_of_forall_affineOpens` and
{name}`AlgebraicGeometry.Scheme.IdealSheafData.map_mem_ideal`.

## Main results

* {forward}`AlgebraicGeometry.Scheme.IdealSheafData.isKilledBy_cokernel_wittIdealSheafInclusion_iff`:
  a nonzero $`e` kills $`WJ / WI` iff $`a^{p^k} \in I(U)` for all affine $`U` and $`a \in J(U)`,
  with $`p^k` the $`p`-part of $`e`.
* {forward}`AlgebraicGeometry.Scheme.IdealSheafData.isoModSerre_wittIdealSheafInclusion_iff`:
  $`WI \to WJ` is an isomorphism up to bounded torsion iff a uniform $`p`-power of every section of
  $`J` lies in $`I`.
* {forward}`AlgebraicGeometry.Scheme.IdealSheafData.isoModSerre_wittIdealSheafInclusion_of_pow_le`:
  for $`I \le J` with $`J^n \le I`, $`WI \to WJ` is an isomorphism up to bounded torsion; in
  particular
  ({forward}`AlgebraicGeometry.Scheme.IdealSheafData.isoModSerre_wittIdealSheafInclusion_pow`), for
  $`n \ne 0`, $`W(I^n) \to WI` is.
* {forward}`AlgebraicGeometry.Scheme.IdealSheafData.isKilledBy_wittIdealSheaf_iff`,
  {forward}`AlgebraicGeometry.Scheme.IdealSheafData.isBoundedTorsion_wittIdealSheaf_iff`: $`e` kills
  $`WJ` iff $`a^{p^k} = 0` for all affine $`U` and $`a \in J(U)`; $`WJ` has bounded torsion iff $`J`
  is nil of bounded exponent.
* {forward}`AlgebraicGeometry.Scheme.IdealSheafData.isoModSerre_wittVectorSheafRestrict_iff`:
  $`WO_X \to \iota_* WO_{V(J)}` is an isomorphism up to bounded torsion iff $`J` is nil of bounded
  exponent; in particular when $`J` is nilpotent
  ({forward}`AlgebraicGeometry.Scheme.IdealSheafData.isoModSerre_wittVectorSheafRestrict_of_isNilpotent`).

## References

* P. Berthelot, S. Bloch and H. Esnault, _On Witt vector cohomology for singular varieties_,
  Compos. Math. 143 (2007), Proposition 2.1 and its proof.
* A. Chatzistamatiou and K. Rülling, _Hodge–Witt cohomology and Witt-rational singularities_,
  Doc. Math. 17 (2012), §3.7 and Lemma 4.6.2.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite CategoryTheory.ObjectProperty

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable (p : ℕ) [hp : Fact p.Prime] {X : Scheme.{u}}

/-- A natural number {lean}`e` kills $`WJ / WI` exactly when $`e \cdot (WJ \to WO_X)` factors
through $`WI`, that is, when it vanishes after restriction to $`V(I)`. -/
private theorem isKilledBy_cokernel_wittIdealSheafInclusion_iff_comp_eq_zero
    {I J : X.IdealSheafData} (h : I ≤ J) (e : ℕ) :
    isKilledBy _ e (cokernel (wittIdealSheafInclusion p h)) ↔
      (e • J.wittIdealSheafι p) ≫ I.wittVectorSheafRestrict p = 0 := by
  rw [prop_isKilledBy_iff, ← cancel_epi (cokernel.π (wittIdealSheafInclusion p h)),
    Preadditive.comp_nsmul, Category.comp_id, comp_zero]
  refine ⟨fun h0 ↦ ?_, fun h0 ↦ ?_⟩
  · -- `e • 𝟙` dies in the cokernel, so it factors through the monomorphism `WI ⟶ WJ`
    have hπ : (e • 𝟙 _) ≫ cokernel.π (wittIdealSheafInclusion p h) = 0 := by
      rw [Preadditive.nsmul_comp, Category.id_comp, h0]
    rw [← Category.id_comp (J.wittIdealSheafι p), ← Preadditive.nsmul_comp,
      ← Abelian.monoLift_comp _ _ hπ]
    simp only [Category.assoc, wittIdealSheafInclusion_wittIdealSheafι_assoc,
      wittIdealSheafι_wittVectorSheafRestrict, comp_zero]
  · -- conversely, lift `e • (WJ ⟶ WO_X)` to `m : WJ ⟶ WI`, so that `m ≫ (WI ⟶ WJ) = e • 𝟙`
    obtain ⟨m, hm⟩ := KernelFork.IsLimit.lift' (I.isLimitWittIdealSheafKernelFork p) _ h0
    have hmf : m ≫ wittIdealSheafInclusion p h = e • 𝟙 _ := by
      rw [← cancel_mono (J.wittIdealSheafι p), Category.assoc,
        wittIdealSheafInclusion_wittIdealSheafι, Preadditive.nsmul_comp, Category.id_comp]
      exact hm
    rw [← Category.id_comp (cokernel.π _), ← Preadditive.nsmul_comp, ← hmf, Category.assoc,
      cokernel.condition, comp_zero]

/-- A natural number {lean}`e` kills $`WJ / WI` exactly when, over every open $`U`, it carries the
sections of $`WJ` into those of $`WI`. -/
private theorem isKilledBy_cokernel_wittIdealSheafInclusion_iff_forall {I J : X.IdealSheafData}
    (h : I ≤ J) (e : ℕ) :
    isKilledBy _ e (cokernel (wittIdealSheafInclusion p h)) ↔
      ∀ (U : X.Opens), ∀ y ∈ WittVector.ideal p (RingHom.ker (J.subschemeι.app U).hom),
        e • y ∈ WittVector.ideal p (RingHom.ker (I.subschemeι.app U).hom) := by
  rw [isKilledBy_cokernel_wittIdealSheafInclusion_iff_comp_eq_zero p h,
    I.comp_wittVectorSheafRestrict_eq_zero_iff p]
  -- on sections, `e • (WJ ⟶ WO_X)` is `x ↦ e • x` by definition of the additive structure
  refine forall_congr' fun U ↦ ⟨fun H y hy ↦ ?_, fun H _ ⟨x, hx⟩ ↦ ?_⟩
  · obtain ⟨x, rfl⟩ := (J.mem_range_wittIdealSheafι_app_iff p U y).2 hy
    exact (I.mem_range_wittIdealSheafι_app_iff p U _).1 (H ⟨x, rfl⟩)
  · subst hx
    exact (I.mem_range_wittIdealSheafι_app_iff p U _).2
      (H _ ((J.mem_range_wittIdealSheafι_app_iff p U _).1 ⟨x, rfl⟩))

/-- *Witt ideal sheaves up to bounded torsion.* Let {lean}`p` vanish on {lean}`X` and $`I \le J` be
ideal sheaves. A nonzero natural number {lean}`e` kills the cokernel of $`WI \to WJ` exactly when
$`a^{p^k} \in I(U)` for every affine open $`U` and every $`a \in J(U)`, where $`p^k` is the largest
power of {lean}`p` dividing {lean}`e`. -/
theorem isKilledBy_cokernel_wittIdealSheafInclusion_iff (hX : (p : Γ(X, ⊤)) = 0)
    {I J : X.IdealSheafData} (h : I ≤ J) {e : ℕ} (he : e ≠ 0) :
    isKilledBy _ e (cokernel (wittIdealSheafInclusion p h)) ↔
      ∀ (U : X.affineOpens), ∀ a ∈ J.ideal U, a ^ p ^ e.factorization p ∈ I.ideal U := by
  rw [isKilledBy_cokernel_wittIdealSheafInclusion_iff_forall]
  refine ⟨fun H U a ha ↦ ?_, fun H U y hy ↦ ?_⟩
  · rcases subsingleton_or_charP hX U with hU | hU
    · exact Subsingleton.elim (0 : Γ(X, U)) (a ^ _) ▸ Ideal.zero_mem _
    · have := (WittVector.forall_nsmul_mem_ideal_iff he).1 (H U)
      rw [ker_subschemeι_app, ker_subschemeι_app] at this
      exact this a ha
  · rcases subsingleton_or_charP hX U with hU | hU
    · have hy0 : e • y = 0 := WittVector.ext fun _ ↦ Subsingleton.elim _ _
      exact hy0 ▸ Ideal.zero_mem _
    · refine (WittVector.forall_nsmul_mem_ideal_iff he).2 (fun a ha ↦ ?_) y hy
      -- Over a general open `U`, test membership in the kernels on affine opens `V ⊆ U`.
      have ha : a ∈ J.sections U := (J.mem_sections_iff).2 (RingHom.mem_ker.1 ha)
      refine RingHom.mem_ker.2 <| (I.mem_sections_iff).1 <| mem_sections_of_forall_affineOpens
        fun V i ↦ ?_
      exact map_pow (X.presheaf.map i.op).hom a _ ▸ H V _ (map_mem_ideal ha V i)

/-- *Witt ideal sheaves agree up to bounded torsion along uniform {lean}`p`-powers.* Let {lean}`p`
vanish on {lean}`X` and $`I \le J` be ideal sheaves. The inclusion $`WI \to WJ` is an isomorphism
modulo the sheaves of bounded torsion exactly when some $`c` has $`a^{p^c} \in I(U)` for every
affine open $`U` and every $`a \in J(U)`. -/
theorem isoModSerre_wittIdealSheafInclusion_iff (hX : (p : Γ(X, ⊤)) = 0)
    {I J : X.IdealSheafData} (h : I ≤ J) :
    (isBoundedTorsion _).isoModSerre (wittIdealSheafInclusion p h) ↔
      ∃ c : ℕ, ∀ (U : X.affineOpens), ∀ a ∈ J.ideal U, a ^ p ^ c ∈ I.ideal U := by
  rw [isoModSerre_iff_of_mono, epiModSerre_iff, prop_isBoundedTorsion_iff_exists_isKilledBy]
  refine ⟨fun ⟨e, he, H⟩ ↦ ⟨_, (isKilledBy_cokernel_wittIdealSheafInclusion_iff p hX h he).1 H⟩,
    fun ⟨c, H⟩ ↦ ⟨p ^ c, pow_ne_zero c hp.out.ne_zero, ?_⟩⟩
  rwa [isKilledBy_cokernel_wittIdealSheafInclusion_iff p hX h (pow_ne_zero c hp.out.ne_zero),
    Nat.factorization_pow_self hp.out]

/-- *Witt ideal sheaves agree up to bounded torsion along a power.* If {lean}`p` vanishes on
{lean}`X` and $`I \le J` are ideal sheaves with $`J^n \le I` for some {lean}`n`, then the inclusion
$`WI \to WJ` is an isomorphism modulo the sheaves of bounded torsion. -/
theorem isoModSerre_wittIdealSheafInclusion_of_pow_le (hX : (p : Γ(X, ⊤)) = 0)
    {I J : X.IdealSheafData} (h : I ≤ J) {n : ℕ} (hn : J ^ n ≤ I) :
    (isBoundedTorsion _).isoModSerre (wittIdealSheafInclusion p h) :=
  (isoModSerre_wittIdealSheafInclusion_iff p hX h).2
    -- `n ≤ p ^ n`, so `a ^ p ^ n ∈ I(U)` for every `a ∈ J(U)`.
    ⟨n, fun U _ ha ↦ pow_mem_ideal_of_pow_le hn (Nat.lt_pow_self hp.out.one_lt).le U ha⟩

/-- *Witt ideal sheaves of powers.* If {lean}`p` vanishes on {lean}`X`, then for $`n \ne 0` the
inclusion $`W(I^n) \to WI` is an isomorphism modulo the sheaves of bounded torsion. -/
theorem isoModSerre_wittIdealSheafInclusion_pow (hX : (p : Γ(X, ⊤)) = 0) (I : X.IdealSheafData)
    {n : ℕ} (hn : n ≠ 0) :
    (isBoundedTorsion _).isoModSerre (wittIdealSheafInclusion p (I.pow_le_self hn)) :=
  isoModSerre_wittIdealSheafInclusion_of_pow_le p hX _ le_rfl

/-- *Witt ideal sheaves of nil ideal sheaves.* Let {lean}`p` vanish on {lean}`X`. A nonzero natural
number {lean}`e` kills the Witt ideal sheaf $`WJ` exactly when $`a^{p^k} = 0` for every affine open
$`U` and every $`a \in J(U)`, where $`p^k` is the largest power of {lean}`p` dividing {lean}`e`. -/
theorem isKilledBy_wittIdealSheaf_iff (hX : (p : Γ(X, ⊤)) = 0) (J : X.IdealSheafData) {e : ℕ}
    (he : e ≠ 0) :
    isKilledBy _ e (J.wittIdealSheaf p) ↔
      ∀ (U : X.affineOpens), ∀ a ∈ J.ideal U, a ^ p ^ e.factorization p = 0 := by
  -- `W(0) = 0`, so the cokernel of `W(0) ⟶ WJ` is `WJ`.
  have hf : wittIdealSheafInclusion p (bot_le : ⊥ ≤ J) = 0 :=
    (isZero_wittIdealSheaf_bot (p := p)).eq_of_src _ _
  rw [(isKilledBy _ e).prop_iff_of_iso (cokernelIsoOfEq hf ≪≫ cokernelZeroIsoTarget).symm,
    isKilledBy_cokernel_wittIdealSheafInclusion_iff p hX bot_le he]
  simp only [ideal_bot, Pi.bot_apply, Ideal.mem_bot]

/-- *Witt ideal sheaves of bounded torsion.* If {lean}`p` vanishes on {lean}`X`, the Witt ideal
sheaf $`WJ` has bounded torsion exactly when {lean}`J` is nil of bounded exponent: some $`c` has
$`a^{p^c} = 0` for every affine open $`U` and every $`a \in J(U)`. -/
theorem isBoundedTorsion_wittIdealSheaf_iff (hX : (p : Γ(X, ⊤)) = 0) (J : X.IdealSheafData) :
    isBoundedTorsion _ (J.wittIdealSheaf p) ↔
      ∃ c : ℕ, ∀ (U : X.affineOpens), ∀ a ∈ J.ideal U, a ^ p ^ c = 0 := by
  rw [prop_isBoundedTorsion_iff_exists_isKilledBy]
  refine ⟨fun ⟨e, he, H⟩ ↦ ⟨_, (isKilledBy_wittIdealSheaf_iff p hX J he).1 H⟩,
    fun ⟨c, H⟩ ↦ ⟨p ^ c, pow_ne_zero c hp.out.ne_zero, ?_⟩⟩
  rwa [isKilledBy_wittIdealSheaf_iff p hX J (pow_ne_zero c hp.out.ne_zero),
    Nat.factorization_pow_self hp.out]

/-- *Rational Witt vectors do not see nilpotents of bounded exponent.* If {lean}`p` vanishes on
{lean}`X`, restricting Witt vectors to the closed subscheme $`V(J)`, $`WO_X \to \iota_* WO_{V(J)}`,
is an isomorphism modulo the sheaves of bounded torsion exactly when {lean}`J` is nil of bounded
exponent.
-/
theorem isoModSerre_wittVectorSheafRestrict_iff (hX : (p : Γ(X, ⊤)) = 0) (J : X.IdealSheafData) :
    (isBoundedTorsion _).isoModSerre (J.wittVectorSheafRestrict p) ↔
      ∃ c : ℕ, ∀ (U : X.affineOpens), ∀ a ∈ J.ideal U, a ^ p ^ c = 0 := by
  rw [isoModSerre_iff_of_epi, monoModSerre_iff, ← isBoundedTorsion_wittIdealSheaf_iff p hX J]
  exact (isBoundedTorsion _).prop_iff_of_iso
    ((kernelIsKernel _).conePointUniqueUpToIso (J.isLimitWittIdealSheafKernelFork p))

/-- *Rational Witt vectors do not see a nilpotent ideal sheaf.* If {lean}`p` vanishes on {lean}`X`
and the ideal sheaf {lean}`J` is nilpotent, for instance the nilradical of a noetherian scheme, then
restricting Witt vectors to $`V(J)`, $`WO_X \to \iota_* WO_{V(J)}`, is an isomorphism modulo the
sheaves of bounded torsion. -/
theorem isoModSerre_wittVectorSheafRestrict_of_isNilpotent (hX : (p : Γ(X, ⊤)) = 0)
    {J : X.IdealSheafData} (hJ : IsNilpotent J) :
    (isBoundedTorsion _).isoModSerre (J.wittVectorSheafRestrict p) := by
  obtain ⟨n, hn⟩ := hJ
  -- `J ^ n = 0` and `n ≤ p ^ n`.
  exact (isoModSerre_wittVectorSheafRestrict_iff p hX J).2
    ⟨n, fun U _ ha ↦ pow_eq_zero_of_mem_ideal hn (Nat.lt_pow_self hp.out.one_lt).le U ha⟩

end AlgebraicGeometry.Scheme.IdealSheafData
