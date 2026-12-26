/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Trace
public import TauCeti.RepresentationTheory.Irreducible.Absolute.Residual
public import TauCeti.RepresentationTheory.Polarization
public import TauCeti.RepresentationTheory.ResiduallyDisjoint
import TauCeti.LinearAlgebra.BilinearForm.Flip
import scripts.DocRoles

set_option doc.verso true

/-!
# The Skinner–Urban lattice datum

Skinner and Urban construct Galois extensions from a congruence between a representation $`\sigma`
and a sum $`\chi' \oplus \rho \oplus \chi` of a character, a middle constituent and the companion
character. The input of their lattice construction (Skinner–Urban, §4.2.3) consists of

* an index-two pair $`G \subseteq H = G \rtimes \{1, c\}` of groups, a local coefficient ring $`A`,
  a local $`A`-algebra $`R` and an $`R`-algebra $`S` (in the applications $`A` is a complete
  discrete valuation ring with fraction field $`F`, $`R` is a local reduced finite flat $`A`-algebra
  with the same residue field, and $`S = R \otimes_A F`);
* (1) a character $`\nu : H \to A^x`;
* (2) a character $`\chi : G \to A^x` whose reduction differs from that of its companion
  $`\chi' = \nu \chi^{-c}` ({name}`TauCeti.companionCharacter`);
* (3) a representation $`\rho` of $`G` on a finite free $`A`-module $`V`, with a perfect
  $`\nu`-polarization (so $`\rho^c \cong \rho^\vee \otimes \nu`), absolutely irreducible reduction,
  and residually disjoint from $`\chi` and from $`\chi'`;
* (4) a representation $`\sigma` of $`G` on $`M \cong S^{n+2}`, $`n` the rank of $`V`, with a
  perfect $`\nu`-polarization, traces in $`R \subseteq S` and finitely generated $`R`-spans of its
  orbits;
* (5) a proper ideal $`I` of $`R` whose contraction $`J = A \cap I` is nonzero, with
  $`A / J \cong R / I`, such that $`tr \sigma \equiv \chi' + tr \rho + \chi` modulo $`I`.

{forward}`TauCeti.IsSkinnerUrbanDatum` records these conditions, and
{forward}`TauCeti.IsPolarizedSkinnerUrbanDatum` adds the compatibility $`\Phi^t = -\nu(c) \Phi` of
$`\nu` with the polarization $`\Phi` of $`\rho` used in Skinner–Urban §4.5.5.

From the datum one obtains the projectors of the residual decomposition: elements of $`A[G]` acting
as the identity on one of $`\chi'`, $`\rho`, $`\chi` and as zero on the other two (Skinner–Urban,
Lemma 4.1.3). The middle rank $`n` is positive. Since the reduction of $`\rho` is absolutely
irreducible, every endomorphism commuting with $`\rho` is a scalar. This is the hypothesis under
which {name}`Representation.IsPolarization.exists_eq_smul_of_isIntertwiningMap` and
{name}`Representation.IsPolarization.flip_eq_or_flip_eq_neg` show that the polarization of $`\rho`
is unique up to a scalar and symmetric or skew-symmetric; here it shows that the compatibility of
$`\nu` with the polarization does not depend on its choice. Finally, the conditions are invariant
under equivalences of the representations $`\rho` and $`\sigma`.

## Conventions

As in {module}`TauCeti.RepresentationTheory.Polarization`, $`\rho^c` is precomposition with
{name}`MulAut.conjNormal` applied to $`c`. The index-two semidirect structure
$`H = G \rtimes \{1, c\}` (in particular $`c \cdot c = 1`) and the hypotheses on $`A`, $`R` and $`S`
listed above are ambient assumptions, not part of the datum: the datum only asks that $`G` be normal
in $`H`, that $`c \in H`, and that $`R \to S` be injective, and the results below hold for any local
$`A`. Residual disjointness is that of {name}`Representation.IsResiduallyDisjoint`, which uses the
monic characteristic polynomial.

## Main definitions

* {forward}`TauCeti.IsSkinnerUrbanDatum`: the conditions (1)–(5) of Skinner–Urban §4.2.3.
* {forward}`TauCeti.IsPolarizedSkinnerUrbanDatum`: a datum with $`\nu` compatible with the
  polarization of $`\rho`.

## Main results

* {forward}`TauCeti.IsSkinnerUrbanDatum.exists_asAlgebraHom_middle`,
  {forward}`TauCeti.IsSkinnerUrbanDatum.exists_asAlgebraHom_character` and
  {forward}`TauCeti.IsSkinnerUrbanDatum.exists_asAlgebraHom_companionCharacter`: the projectors onto
  the three residual constituents.
* {forward}`TauCeti.IsSkinnerUrbanDatum.finrank_pos`: the middle rank is positive.
* {forward}`TauCeti.IsSkinnerUrbanDatum.sub_mem_of_algebraMap_eq_trace`: the trace congruence
  $`tr \sigma \equiv \chi' + tr \rho + \chi` modulo $`I`.
* {forward}`TauCeti.IsSkinnerUrbanDatum.exists_algebraMap_eq_trace_asAlgebraHom_and_sub_mem`: the
  trace congruence for elements of the group algebra, acting through any monoid homomorphism to
  $`G`.
* {forward}`TauCeti.IsSkinnerUrbanDatum.algebraMap_intertwiningMap_surjective`: the endomorphisms
  commuting with $`\rho` are scalars.
* {forward}`TauCeti.isPolarizedSkinnerUrbanDatum_iff`: compatibility may be tested on any perfect
  polarization of $`\rho`.
* {forward}`TauCeti.IsSkinnerUrbanDatum.congr` and
  {forward}`TauCeti.IsPolarizedSkinnerUrbanDatum.congr`: transport of the datum and of a
  $`\nu`-polarized datum along equivalences of $`\rho` and $`\sigma`.

## References

* C. Skinner, E. Urban, _The Iwasawa main conjectures for GL₂_, Invent. Math. 195 (2014),
  §4.1.2, Lemma 4.1.3, §4.2.2 and §4.2.3.
* X. Wan, _The Iwasawa main conjecture for Hilbert modular forms_, Forum Math. Sigma 3 (2015),
  §9.2.1.
-/

public section

open IsLocalRing Representation
open LinearMap (BilinForm)

namespace TauCeti

variable {H : Type*} [Group H] {G : Subgroup H} [G.Normal]
  {A R S : Type*} [CommRing A] [IsLocalRing A] [CommRing R] [CommRing S] [Algebra A R]
  [Algebra R S]
  {V M : Type*} [AddCommGroup V] [Module A V] [Module.Free A V] [Module.Finite A V]
  [AddCommGroup M] [Module S M] [Module R M]

/-- The conditions (1)–(5) of Skinner–Urban §4.2.3 on a *lattice datum*
$`(\nu, \chi, \rho, \sigma, I)` for the normal subgroup {lean}`G` of {lean}`H` and $`c \in H`: the
reduction of the character {lean}`χ` differs from that of its companion $`\chi' = \nu \chi^{-c}`;
the representation {lean}`ρ` on the finite free {lean}`A`-module {lean}`V` has a perfect
{lean}`ν`-polarization, absolutely irreducible reduction, and is residually disjoint from {lean}`χ`
and from $`\chi'`; the representation {lean}`σ` on $`M \cong S^{n+2}` ($`n` the rank of {lean}`V`)
has a perfect {lean}`ν`-polarization, traces in the subring {lean}`R` of {lean}`S` and finitely
generated {lean}`R`-spans of orbits; and {lean}`I` is a proper ideal of {lean}`R` with nonzero
contraction $`J` to {lean}`A`, with $`A / J \cong R / I`, such that the traces of {lean}`σ` are
congruent to $`\chi' + tr \rho + \chi` modulo {lean}`I`. -/
structure IsSkinnerUrbanDatum [IsScalarTower R S M] (c : H) (ν : H →* Aˣ) (χ : G →* Aˣ)
    (ρ : Representation A G V) (σ : Representation S G M) (I : Ideal R) : Prop where
  /-- (2) The reductions of {lean}`χ` and of its companion $`\chi' = \nu \chi^{-c}` differ. -/
  exists_residue_ne : ∃ g, residue A (χ g) ≠ residue A (companionCharacter c ν χ g)
  /-- (3) {lean}`ρ` has a perfect {lean}`ν`-polarization, so $`\rho^c \cong \rho^\vee \otimes \nu`.
-/
  exists_isPolarization_rho :
    ∃ Φ : BilinForm A V, ρ.IsPolarization c ν Φ ∧ Function.Surjective Φ.flip
  /-- (3) The reduction of {lean}`ρ` is absolutely irreducible. -/
  isAbsolutelyIrreducible_baseChange : (ρ.baseChange (ResidueField A)).IsAbsolutelyIrreducible
  /-- (3) {lean}`ρ` is residually disjoint from {lean}`χ`. -/
  isResiduallyDisjoint_ofLinearCharacter : ρ.IsResiduallyDisjoint (ofLinearCharacter χ)
  /-- (3) {lean}`ρ` is residually disjoint from the companion $`\chi'`. -/
  isResiduallyDisjoint_companionCharacter :
    ρ.IsResiduallyDisjoint (ofLinearCharacter (companionCharacter c ν χ))
  /-- (4) {lean}`R` is a subring of {lean}`S`, so the traces of {lean}`σ` determine their elements
  of {lean}`R` (in Skinner–Urban, $`S = R \otimes_A F` with {lean}`R` flat over {lean}`A`). -/
  algebraMap_injective : Function.Injective (algebraMap R S)
  /-- (4) {lean}`M` is free of rank $`n + 2` over {lean}`S`, where $`n` is the rank of {lean}`V`. -/
  nonempty_linearEquiv : Nonempty (M ≃ₗ[S] (Fin (Module.finrank A V + 2) → S))
  /-- (4) {lean}`σ` has a perfect {lean}`ν`-polarization, so
  $`\sigma^c \cong \sigma^\vee \otimes \nu`. -/
  exists_isPolarization_sigma : ∃ Φ : BilinForm S M,
    σ.IsPolarization c
      ((Units.map ((algebraMap R S).comp (algebraMap A R)).toMonoidHom).comp ν) Φ ∧
      Function.Surjective Φ.flip
  /-- (4) The {lean}`R`-span of every orbit of {lean}`σ` is finitely generated. -/
  fg_span_range (v : M) : (Submodule.span R (Set.range fun g ↦ σ g v)).FG
  /-- (5) {lean}`I` is proper. -/
  ne_top : I ≠ ⊤
  /-- (5) The contraction $`J = A \cap I` is nonzero. -/
  comap_ne_bot : I.comap (algebraMap A R) ≠ ⊥
  /-- (5) {lean}`A` maps onto $`R / I`, so that $`A / J \cong R / I`. -/
  quotientMk_comp_algebraMap_surjective :
    Function.Surjective ((Ideal.Quotient.mk I).comp (algebraMap A R))
  /-- (5) The traces of {lean}`σ` lie in {lean}`R` and are congruent to $`\chi' + tr \rho + \chi`
  modulo {lean}`I`. -/
  exists_algebraMap_eq_trace_and_sub_mem (g : G) :
    ∃ t : R, algebraMap R S t = LinearMap.trace S M (σ g) ∧
      t - algebraMap A R (companionCharacter c ν χ g + LinearMap.trace A V (ρ g) + χ g) ∈ I

/-- A lattice datum is *{lean}`ν`-polarized* when {lean}`ν` is compatible with the polarization of
{lean}`ρ`: some perfect {lean}`ν`-polarization $`\Phi` of {lean}`ρ` satisfies
$`\Phi^t = -\nu(c) \Phi` (Skinner–Urban, §4.2.2 and §4.5.5). By
{forward}`TauCeti.IsPolarizedSkinnerUrbanDatum.flip_eq_neg_smul`, every perfect
{lean}`ν`-polarization of {lean}`ρ` then satisfies it. -/
structure IsPolarizedSkinnerUrbanDatum [IsScalarTower R S M] (c : H) (ν : H →* Aˣ) (χ : G →* Aˣ)
    (ρ : Representation A G V) (σ : Representation S G M) (I : Ideal R) : Prop
    extends IsSkinnerUrbanDatum c ν χ ρ σ I where
  /-- Some perfect {lean}`ν`-polarization $`\Phi` of {lean}`ρ` satisfies $`\Phi^t = -\nu(c) \Phi`.
-/
  exists_flip_eq_neg_smul : ∃ Φ : BilinForm A V, ρ.IsPolarization c ν Φ ∧
    Function.Surjective Φ.flip ∧ Φ.flip = -(ν c : A) • Φ

variable [IsScalarTower R S M]

namespace IsSkinnerUrbanDatum

variable {c : H} {ν : H →* Aˣ} {χ : G →* Aˣ} {ρ : Representation A G V}
  {σ : Representation S G M} {I : Ideal R}

/-- The lines of {lean}`χ` and of its companion $`\chi'` are residually disjoint. -/
theorem isResiduallyDisjoint_ofLinearCharacter_companionCharacter
    (h : IsSkinnerUrbanDatum c ν χ ρ σ I) :
    (ofLinearCharacter χ).IsResiduallyDisjoint (ofLinearCharacter (companionCharacter c ν χ)) :=
  isResiduallyDisjoint_ofLinearCharacter_iff.2 h.exists_residue_ne

/-- *The projector onto the middle constituent* (Skinner–Urban, Lemma 4.1.3): some $`e \in A[G]`
acts as the identity on {lean}`ρ` and as zero on {lean}`χ` and on $`\chi'`. -/
theorem exists_asAlgebraHom_middle (h : IsSkinnerUrbanDatum c ν χ ρ σ I) :
    ∃ e : MonoidAlgebra A G, ρ.asAlgebraHom e = 1 ∧
      (ofLinearCharacter χ).asAlgebraHom e = 0 ∧
      (ofLinearCharacter (companionCharacter c ν χ)).asAlgebraHom e = 0 :=
  h.isResiduallyDisjoint_ofLinearCharacter.exists_asAlgebraHom_of_isResiduallyDisjoint
    h.isResiduallyDisjoint_companionCharacter

/-- *The projector onto the line of {lean}`χ`* (Skinner–Urban, Lemma 4.1.3): some $`e \in A[G]` acts
as the identity on {lean}`χ` and as zero on {lean}`ρ` and on $`\chi'`. -/
theorem exists_asAlgebraHom_character (h : IsSkinnerUrbanDatum c ν χ ρ σ I) :
    ∃ e : MonoidAlgebra A G, (ofLinearCharacter χ).asAlgebraHom e = 1 ∧
      ρ.asAlgebraHom e = 0 ∧
      (ofLinearCharacter (companionCharacter c ν χ)).asAlgebraHom e = 0 :=
  h.isResiduallyDisjoint_ofLinearCharacter.symm.exists_asAlgebraHom_of_isResiduallyDisjoint
    h.isResiduallyDisjoint_ofLinearCharacter_companionCharacter

/-- *The projector onto the line of the companion $`\chi'`* (Skinner–Urban, Lemma 4.1.3): some
$`e \in A[G]` acts as the identity on $`\chi'` and as zero on {lean}`ρ` and on {lean}`χ`. -/
theorem exists_asAlgebraHom_companionCharacter (h : IsSkinnerUrbanDatum c ν χ ρ σ I) :
    ∃ e : MonoidAlgebra A G, (ofLinearCharacter (companionCharacter c ν χ)).asAlgebraHom e = 1 ∧
      ρ.asAlgebraHom e = 0 ∧ (ofLinearCharacter χ).asAlgebraHom e = 0 :=
  h.isResiduallyDisjoint_companionCharacter.symm.exists_asAlgebraHom_of_isResiduallyDisjoint
    h.isResiduallyDisjoint_ofLinearCharacter_companionCharacter.symm

/-- *The middle rank is positive*: the reduction of {lean}`ρ` is absolutely irreducible, so
$`V \ne 0`. In particular a pair of characters alone is never a lattice datum. -/
theorem finrank_pos (h : IsSkinnerUrbanDatum c ν χ ρ σ I) : 0 < Module.finrank A V := by
  have := h.isAbsolutelyIrreducible_baseChange.finrank_pos
  rwa [Module.finrank_baseChange] at this

/-- The module of the middle constituent is nonzero. -/
theorem nontrivial (h : IsSkinnerUrbanDatum c ν χ ρ σ I) : Nontrivial V :=
  Module.nontrivial_of_finrank_pos h.finrank_pos

/-- The traces of {lean}`σ` lie in {lean}`R`. -/
theorem trace_mem_range (h : IsSkinnerUrbanDatum c ν χ ρ σ I) (g : G) :
    LinearMap.trace S M (σ g) ∈ (algebraMap R S).range :=
  let ⟨t, ht, _⟩ := h.exists_algebraMap_eq_trace_and_sub_mem g
  ⟨t, ht⟩

/-- *The trace congruence* $`tr \sigma \equiv \chi' + tr \rho + \chi` modulo {lean}`I`: every
element of {lean}`R` mapping to a trace of {lean}`σ` is congruent to $`\chi' + tr \rho + \chi`
modulo {lean}`I`. -/
theorem sub_mem_of_algebraMap_eq_trace (h : IsSkinnerUrbanDatum c ν χ ρ σ I) {g : G} {t : R}
    (ht : algebraMap R S t = LinearMap.trace S M (σ g)) :
    t - algebraMap A R (companionCharacter c ν χ g + LinearMap.trace A V (ρ g) + χ g) ∈ I := by
  obtain ⟨t', ht', hI⟩ := h.exists_algebraMap_eq_trace_and_sub_mem g
  rwa [h.algebraMap_injective (ht.trans ht'.symm)]

/-- *The trace congruence on the group algebra.* For a lattice datum, a monoid homomorphism
{lean}`f : K →* G` and $`x \in A[K]`, the trace of {lean}`x` acting on {lean}`M` through {lean}`f`
lies in {lean}`R` and is congruent to $`\chi'(x) + tr(x | V) + \chi(x)` modulo {lean}`I`. For
{lean}`f` the identity this extends the trace congruence of the datum from {lean}`G` to $`A[G]`; for
{lean}`f` the inclusion of a subgroup $`D` it is the congruence on $`A[D]`. -/
theorem exists_algebraMap_eq_trace_asAlgebraHom_and_sub_mem
    (h : IsSkinnerUrbanDatum c ν χ ρ σ I) {K : Type*} [Monoid K] (f : K →* G)
    (x : MonoidAlgebra A K) :
    ∃ t : R, algebraMap R S t = LinearMap.trace S M (Representation.asAlgebraHom (σ.comp f)
        (MonoidAlgebra.mapRingHom K ((algebraMap R S).comp (algebraMap A R)) x)) ∧
      t - algebraMap A R
          (MonoidAlgebra.lift A A K ((Units.coeHom A).comp ((companionCharacter c ν χ).comp f)) x +
            LinearMap.trace A V (Representation.asAlgebraHom (ρ.comp f) x) +
            MonoidAlgebra.lift A A K ((Units.coeHom A).comp (χ.comp f)) x) ∈ I := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => exact ⟨0, by simp, by simp⟩
  | add x y hx hy =>
    obtain ⟨t, ht, htI⟩ := hx
    obtain ⟨u, hu, huI⟩ := hy
    refine ⟨t + u, by simp [ht, hu], ?_⟩
    convert I.add_mem htI huI using 1
    simp only [map_add]
    ring
  | single k a =>
    obtain ⟨t, ht, htI⟩ := h.exists_algebraMap_eq_trace_and_sub_mem (f k)
    refine ⟨algebraMap A R a * t, ?_, ?_⟩
    · simp [MonoidAlgebra.mapRingHom_single, asAlgebraHom_single, ht,
        Algebra.smul_def (A := S)]
    · convert I.mul_mem_left (algebraMap A R a) htI using 1
      simp only [MonoidAlgebra.lift_single, asAlgebraHom_single, MonoidHom.comp_apply,
        Units.coeHom_apply, map_smul, smul_eq_mul, map_add, map_mul]
      ring

/-- Every endomorphism of {lean}`V` commuting with {lean}`ρ` is a scalar, because the reduction of
{lean}`ρ` is absolutely irreducible. This is the hypothesis of the uniqueness and sign results for
the polarization of {lean}`ρ`, such as {name}`Representation.IsPolarization.flip_eq_or_flip_eq_neg`.
-/
theorem algebraMap_intertwiningMap_surjective (h : IsSkinnerUrbanDatum c ν χ ρ σ I) :
    Function.Surjective (algebraMap A (IntertwiningMap ρ ρ)) :=
  algebraMap_intertwiningMap_surjective_of_isAbsolutelyIrreducible_baseChange
    h.isAbsolutelyIrreducible_baseChange

/-- *Transport of a lattice datum along equivalences* of the middle constituent $`\rho \simeq \rho'`
and of the representation $`\sigma \simeq \sigma'`: the characters {lean}`ν`, {lean}`χ` and the
ideal {lean}`I` are unchanged. -/
theorem congr {V' M' : Type*} [AddCommGroup V'] [Module A V'] [Module.Free A V']
    [Module.Finite A V'] [AddCommGroup M'] [Module S M'] [Module R M'] [IsScalarTower R S M']
    {ρ' : Representation A G V'} {σ' : Representation S G M'}
    (h : IsSkinnerUrbanDatum c ν χ ρ σ I) (e : ρ.Equiv ρ') (f : σ.Equiv σ') :
    IsSkinnerUrbanDatum c ν χ ρ' σ' I where
  exists_residue_ne := h.exists_residue_ne
  algebraMap_injective := h.algebraMap_injective
  exists_isPolarization_rho :=
    let ⟨Φ, hΦ, hΦs⟩ := h.exists_isPolarization_rho
    ⟨_, hΦ.congr e, BilinForm.congr_flip_surjective e.toLinearEquiv hΦs⟩
  isAbsolutelyIrreducible_baseChange :=
    ((e.baseChange (ResidueField A)).isAbsolutelyIrreducible_iff).1
      h.isAbsolutelyIrreducible_baseChange
  isResiduallyDisjoint_ofLinearCharacter :=
    h.isResiduallyDisjoint_ofLinearCharacter.congr e (.refl _)
  isResiduallyDisjoint_companionCharacter :=
    h.isResiduallyDisjoint_companionCharacter.congr e (.refl _)
  nonempty_linearEquiv :=
    let ⟨g⟩ := h.nonempty_linearEquiv
    ⟨e.toLinearEquiv.finrank_eq ▸ f.toLinearEquiv.symm.trans g⟩
  exists_isPolarization_sigma :=
    let ⟨Φ, hΦ, hΦs⟩ := h.exists_isPolarization_sigma
    ⟨_, hΦ.congr f, BilinForm.congr_flip_surjective f.toLinearEquiv hΦs⟩
  fg_span_range v := by
    have hv : Set.range (fun g ↦ σ' g v) =
        (f.toLinearEquiv.restrictScalars R).toLinearMap '' Set.range fun g ↦ σ g (f.symm v) := by
      rw [← Set.range_comp]
      refine congrArg Set.range (funext fun g ↦ ?_)
      simpa using (IntertwiningMap.isIntertwining σ σ' f.toIntertwiningMap g (f.symm v)).symm
    rw [hv, Submodule.span_image]
    exact (h.fg_span_range _).map _
  ne_top := h.ne_top
  comap_ne_bot := h.comap_ne_bot
  quotientMk_comp_algebraMap_surjective := h.quotientMk_comp_algebraMap_surjective
  exists_algebraMap_eq_trace_and_sub_mem g := by
    rw [← f.conj_apply_self g, LinearMap.trace_conj', ← e.conj_apply_self g,
      LinearMap.trace_conj']
    exact h.exists_algebraMap_eq_trace_and_sub_mem g

end IsSkinnerUrbanDatum

variable {c : H} {ν : H →* Aˣ} {χ : G →* Aˣ} {ρ : Representation A G V}
  {σ : Representation S G M} {I : Ideal R}

/-- *Compatibility may be tested on any polarization.* For a lattice datum and any perfect
{lean}`ν`-polarization {lean}`Φ` of the middle constituent, the datum is {lean}`ν`-polarized exactly
when $`\Phi^t = -\nu(c) \Phi` (Skinner–Urban, §4.2.2). -/
theorem isPolarizedSkinnerUrbanDatum_iff (h : IsSkinnerUrbanDatum c ν χ ρ σ I)
    {Φ : BilinForm A V} (hΦ : ρ.IsPolarization c ν Φ) (hΦs : Function.Surjective Φ.flip) :
    IsPolarizedSkinnerUrbanDatum c ν χ ρ σ I ↔ Φ.flip = -(ν c : A) • Φ := by
  refine ⟨fun hp ↦ ?_, fun hflip ↦ ⟨h, Φ, hΦ, hΦs, hflip⟩⟩
  obtain ⟨Φ', hΦ', hΦ's, hflip'⟩ := hp.exists_flip_eq_neg_smul
  exact (hΦ'.flip_eq_neg_smul_iff hΦ's hΦ hΦs h.algebraMap_intertwiningMap_surjective).1 hflip'

/-- In a {lean}`ν`-polarized lattice datum, *every* perfect {lean}`ν`-polarization {lean}`Φ` of the
middle constituent satisfies $`\Phi^t = -\nu(c) \Phi`. -/
theorem IsPolarizedSkinnerUrbanDatum.flip_eq_neg_smul
    (h : IsPolarizedSkinnerUrbanDatum c ν χ ρ σ I) {Φ : BilinForm A V}
    (hΦ : ρ.IsPolarization c ν Φ) (hΦs : Function.Surjective Φ.flip) :
    Φ.flip = -(ν c : A) • Φ :=
  (isPolarizedSkinnerUrbanDatum_iff h.toIsSkinnerUrbanDatum hΦ hΦs).1 h

/-- *Transport of a {lean}`ν`-polarized lattice datum along equivalences* of the middle constituent
$`\rho \simeq \rho'` and of the representation $`\sigma \simeq \sigma'`. -/
theorem IsPolarizedSkinnerUrbanDatum.congr {V' M' : Type*} [AddCommGroup V'] [Module A V']
    [Module.Free A V'] [Module.Finite A V'] [AddCommGroup M'] [Module S M'] [Module R M']
    [IsScalarTower R S M'] {ρ' : Representation A G V'} {σ' : Representation S G M'}
    (h : IsPolarizedSkinnerUrbanDatum c ν χ ρ σ I) (e : ρ.Equiv ρ') (f : σ.Equiv σ') :
    IsPolarizedSkinnerUrbanDatum c ν χ ρ' σ' I where
  toIsSkinnerUrbanDatum := h.toIsSkinnerUrbanDatum.congr e f
  exists_flip_eq_neg_smul :=
    let ⟨Φ, hΦ, hΦs, hflip⟩ := h.exists_flip_eq_neg_smul
    ⟨_, hΦ.congr e, BilinForm.congr_flip_surjective e.toLinearEquiv hΦs, by
      rw [BilinForm.congr_flip, hflip, map_smul]⟩

end TauCeti
