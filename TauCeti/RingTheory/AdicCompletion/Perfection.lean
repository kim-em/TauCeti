/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdicCompletion.Topology
public import Mathlib.RingTheory.Perfectoid.Untilt
public import TauCeti.RingTheory.AdicCompletion.Principal
public import TauCeti.RingTheory.Perfection
import TauCeti.RingTheory.Ideal.Quotient.Frobenius
import scripts.DocRoles

set_option doc.verso true

/-!
# Adic completeness and change-of-ideal isomorphisms of ring perfections and tilts

Let $`R` be a commutative ring of prime characteristic $`p` and
$`w \in \operatorname{Perfection}(R, p)` an element whose zeroth coordinate
$`\operatorname{coeff}(R, p, 0, w)` vanishes. For every coordinate index $`m` and every exponent
$`j \ge p^m`, the $`m`-th coordinate of $`w^j` vanishes, because
$`\operatorname{coeff}(R, p, m, w)^{p^m}` is $`\operatorname{coeff}(R, p, 0, w) = 0`. Consequently
every formal series $`\sum_j w^j \cdot c(j)` in $`\operatorname{Perfection}(R, p)` is coordinatewise
finite, and $`\operatorname{Perfection}(R, p)` is $`(w)`-adically complete and separated without any
completeness assumption on $`R`.

When $`A` is complete for two ideals $`I \le J` whose quotients have characteristic $`p`, reducing
modulo $`J` induces a ring isomorphism
$`\operatorname{Perfection}(A / I, p) \simeq_{+*} \operatorname{Perfection}(A / J, p)`:
multiplicatively, both sides are isomorphic to $`\operatorname{Perfection}(A, p)` through
{name}`Perfection.quotientMulEquiv`. Specialising to $`I = (p)` and $`J = (\varpi)` for an element
$`\varpi^\flat \in \operatorname{PreTilt}(A, p)` whose untilt
$`\varpi = \operatorname{untilt}(\varpi^\flat)` divides $`p` (or has a positive power dividing $`p`)
and makes $`A` $`\varpi`-adically complete shows that $`\operatorname{PreTilt}(A, p)` is
$`\varpi^\flat`-adically complete. In the opposite direction, if $`p` divides a power $`\varpi^n`,
then the zeroth coordinate of $`(\varpi^\flat)^n` vanishes and $`\operatorname{PreTilt}(A, p)` is
again $`\varpi^\flat`-adically complete, with no completeness assumption on $`A` beyond the
$`p`-adic one.

The same change of ideal works for monoid maps out of a commutative monoid $`M` on which
$`x \mapsto x^p` is bijective, and it allows a larger ideal that is not a defining ideal. If $`A` is
$`I`-adically complete with $`p \in I`, monoid maps from $`M` to $`A` correspond to monoid maps from
$`M` to $`A / I` through {name}`Perfection.liftMonoidHom` and {name}`Perfection.quotientMulEquiv`;
and if $`I \le J` with $`x^p \in I` for every $`x \in J`, monoid maps from $`M` to $`A / I`
correspond to monoid maps from $`M` to $`A / J`, since Frobenius factors through $`A / J \to A / I`
({name}`Ideal.bijective_factor_comp_monoidHom`). Here $`p \in J` suffices in place of $`p \in I`:
then $`p^p \in I`, and $`A` is also complete along $`I \sqcup (p)`
({name}`IsAdicComplete.sup_span_singleton_of_pow_mem`). The main example of such a $`J` is the ideal
of elements with divided powers of a $`p`-adically complete ring.

## Main definitions

* {forward}`Perfection.quotientRingEquiv`:
  $`\operatorname{Perfection}(A / I, p) \simeq_{+*} \operatorname{Perfection}(A / J, p)` for
  $`I \le J` when $`A` is both $`I`- and $`J`-adically complete and both quotients have
  characteristic $`p`.

## Main results

* {forward}`Perfection.isAdicComplete_span_singleton_of_coeff_zero_eq_zero`:
  $`\operatorname{Perfection}(R, p)` is $`(w)`-adically complete whenever
  $`\operatorname{coeff}(R, p, 0, w) = 0`.
* {forward}`PreTilt.isAdicComplete_span_singleton`,
  {forward}`PreTilt.isAdicComplete_span_singleton_of_pow_dvd`: $`\operatorname{PreTilt}(A, p)` is
  $`(\varpi^\flat)`-adically complete when $`\operatorname{untilt}(\varpi^\flat) \mid p` (or
  $`\operatorname{untilt}(\varpi^\flat)^k \mid p` for $`k \ne 0`) and $`A` is
  $`(\operatorname{untilt}(\varpi^\flat))`-adically complete.
* {forward}`IsAdicComplete.bijective_mk_comp_monoidHom`: for $`A` complete along $`I` and
  $`J \supseteq I` with $`p \in J` and $`x^p \in I` for $`x \in J`, every monoid map $`M \to A / J`
  from a monoid on which $`x \mapsto x^p` is bijective lifts uniquely to a monoid map from $`M` to
  $`A`.
* {forward}`PreTilt.isAdicComplete_span_singleton_of_dvd_untilt_pow`:
  $`\operatorname{PreTilt}(A, p)` is $`(\varpi^\flat)`-adically complete when $`p` divides a power
  of $`\operatorname{untilt}(\varpi^\flat)`.

## References

* B. Bhatt, M. Morrow, P. Scholze, _Integral $`p`-adic Hodge theory_, Lemma 3.2(i) and Lemma 3.10.
* P. Scholze, _Étale cohomology of diamonds_, Lemma 3.4.
-/

public section

open Ideal Finset

namespace Perfection

section AdicComplete

variable {R : Type*} [CommRing R] {p : ℕ} [hp : Fact p.Prime] [CharP R p]

/-- If the zeroth coordinate of {lean}`w : Perfection R p` vanishes, then the {lean}`m`-th
coordinate of $`w^j` vanishes for every $`j \ge p^m`. -/
theorem coeff_pow_eq_zero_of_coeff_zero_eq_zero {w : Perfection R p} (hw : coeff R p 0 w = 0)
    {m j : ℕ} (hj : p ^ m ≤ j) : coeff R p m (w ^ j) = 0 := by
  have hpm : coeff R p m (w ^ p ^ m) = 0 := by
    have h := coeffMonoidHom_pow_p_pow w 0 m
    rw [zero_add, coeffMonoidHom_eq_coeff, coeffMonoidHom_eq_coeff] at h
    exact h.trans hw
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [pow_add, map_mul, hpm, zero_mul]

/-- If {lean}`coeff R p 0 w = 0`, then {lean}`Perfection R p` is $`(w)`-adically separated. -/
theorem isHausdorff_span_singleton_of_coeff_zero_eq_zero {w : Perfection R p}
    (hw : coeff R p 0 w = 0) : IsHausdorff (span {w}) (Perfection R p) where
  haus' f hf := Perfection.ext fun m ↦ by
    have hm := hf (p ^ m)
    rw [smul_eq_mul, mul_top, SModEq.zero, span_singleton_pow, mem_span_singleton] at hm
    obtain ⟨g, rfl⟩ := hm
    rw [map_mul, coeff_pow_eq_zero_of_coeff_zero_eq_zero hw le_rfl, zero_mul, map_zero]

/-- Coordinatewise finite sum of the formal series $`\sum_j w^j \cdot c(j)` in
{lean}`Perfection R p` when {lean}`coeff R p 0 w = 0`: at coordinate $`m`, all terms with
$`j \ge p^m` vanish. -/
private def tsumPowMul {w : Perfection R p} (hw : coeff R p 0 w = 0)
    (c : ℕ → Perfection R p) : Perfection R p :=
  ⟨fun m ↦ ∑ j ∈ range (p ^ m), coeff R p m (w ^ j * c j), fun m ↦ by
    rw [← frobenius_def, map_sum]
    have hterm (j : ℕ) :
        frobenius R p (coeff R p (m + 1) (w ^ j * c j)) = coeff R p m (w ^ j * c j) := by
      rw [frobenius_def, coeff_pow_p']
    simp_rw [hterm]
    refine (sum_subset (range_mono (Nat.pow_le_pow_right hp.out.pos m.le_succ)) ?_).symm
    intro j _ hj
    rw [mem_range, not_lt] at hj
    rw [map_mul, coeff_pow_eq_zero_of_coeff_zero_eq_zero hw hj, zero_mul]⟩

private theorem tsumPowMul_eq_sum_add {w : Perfection R p} (hw : coeff R p 0 w = 0)
    (c : ℕ → Perfection R p) (n : ℕ) :
    tsumPowMul hw c =
      (∑ j ∈ range n, w ^ j * c j) + w ^ n * tsumPowMul hw (fun k ↦ c (n + k)) := by
  refine Perfection.ext fun m ↦ ?_
  have hext : coeff R p m (tsumPowMul hw c) =
      ∑ j ∈ range (n + p ^ m), coeff R p m (w ^ j * c j) := by
    refine sum_subset (range_mono (Nat.le_add_left (p ^ m) n)) fun j _ hj ↦ ?_
    rw [mem_range, not_lt] at hj
    rw [map_mul, coeff_pow_eq_zero_of_coeff_zero_eq_zero hw hj, zero_mul]
  rw [hext, sum_range_add, map_add, map_sum, map_mul]
  congr 1
  -- Unfold `coeff` on `tsumPowMul` at coordinate `m`, where `range (p ^ m)` matches the outer sum.
  change ∑ k ∈ range (p ^ m), coeff R p m (w ^ (n + k) * c (n + k)) =
    coeff R p m (w ^ n) * ∑ k ∈ range (p ^ m), coeff R p m (w ^ k * c (n + k))
  rw [mul_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [pow_add, mul_assoc, map_mul]

/-- If {lean}`coeff R p 0 w = 0`, then {lean}`Perfection R p` is $`(w)`-adically precomplete. -/
theorem isPrecomplete_span_singleton_of_coeff_zero_eq_zero {w : Perfection R p}
    (hw : coeff R p 0 w = 0) : IsPrecomplete (span {w}) (Perfection R p) where
  prec' f hf := by
    have hd (n : ℕ) : ∃ c : Perfection R p, w ^ n * c = f (n + 1) - f n := by
      have h := SModEq.sub_mem.mp (hf (Nat.le_succ n)).symm
      rw [smul_eq_mul, mul_top, span_singleton_pow, mem_span_singleton] at h
      obtain ⟨c, hc⟩ := h
      exact ⟨c, hc.symm⟩
    choose c hc using hd
    have htel (n : ℕ) : ∑ j ∈ range n, w ^ j * c j = f n - f 0 := by
      simp_rw [hc]
      exact sum_range_sub f n
    refine ⟨tsumPowMul hw c + f 0, fun n ↦ ?_⟩
    rw [SModEq.sub_mem, smul_eq_mul, mul_top, span_singleton_pow, mem_span_singleton,
      tsumPowMul_eq_sum_add hw c n, htel n]
    exact ⟨-tsumPowMul hw (fun k ↦ c (n + k)), by ring⟩

/-- *Adic completeness of a perfection.* Over any commutative ring {lean}`R` of characteristic
{lean}`p`, {lean}`Perfection R p` is complete and separated for the principal ideal generated by any
{lean}`w` with {lean}`coeff R p 0 w = 0`. -/
theorem isAdicComplete_span_singleton_of_coeff_zero_eq_zero {w : Perfection R p}
    (hw : coeff R p 0 w = 0) : IsAdicComplete (span {w}) (Perfection R p) where
  toIsHausdorff := isHausdorff_span_singleton_of_coeff_zero_eq_zero hw
  toIsPrecomplete := isPrecomplete_span_singleton_of_coeff_zero_eq_zero hw

end AdicComplete

section QuotientRingEquiv

variable (p : ℕ) [Fact p.Prime] {A : Type*} [CommRing A] {I J : Ideal A}
  [CharP (A ⧸ I) p] [CharP (A ⧸ J) p] [IsAdicComplete I A] [IsAdicComplete J A]

/-- *Change of ideal in the perfection of a quotient.* If {lean}`A` is complete for two ideals
$`I \le J` whose quotients have characteristic {lean}`p`, reducing every coordinate from $`A / I` to
$`A / J` is a ring isomorphism {lean}`Perfection (A ⧸ I) p ≃+* Perfection (A ⧸ J) p` (compare
Bhatt–Morrow–Scholze, _Integral {lean}`p`-adic Hodge theory_, Lemma 3.2(i)). -/
noncomputable def quotientRingEquiv (hIJ : I ≤ J) :
    Perfection (A ⧸ I) p ≃+* Perfection (A ⧸ J) p :=
  RingEquiv.ofBijective (map p (Ideal.Quotient.factor hIJ)) <| by
    let e : Perfection (A ⧸ I) p ≃* Perfection (A ⧸ J) p :=
      (quotientMulEquiv p I).symm.trans (quotientMulEquiv p J)
    have heq : ⇑(map p (Ideal.Quotient.factor hIJ)) = ⇑e := by
      funext x
      obtain ⟨y, rfl⟩ := (quotientMulEquiv p I).surjective x
      refine Perfection.ext fun n ↦ ?_
      simp [e]
    rw [heq]
    exact e.bijective

/-- {name}`Perfection.quotientRingEquiv` applies {name}`Ideal.Quotient.factor` at every coordinate.
-/
@[simp]
theorem coeff_quotientRingEquiv (hIJ : I ≤ J) (x : Perfection (A ⧸ I) p) (n : ℕ) :
    coeff (A ⧸ J) p n (quotientRingEquiv p hIJ x) =
      Ideal.Quotient.factor hIJ (coeff (A ⧸ I) p n x) := by
  simp [quotientRingEquiv]

/-- {name}`Perfection.teichmuller₀` is invariant under {name}`Perfection.quotientRingEquiv`. -/
@[simp]
theorem teichmuller₀_quotientRingEquiv (hIJ : I ≤ J) (x : Perfection (A ⧸ I) p) :
    teichmuller₀ p J (quotientRingEquiv p hIJ x) = teichmuller₀ p I x := by
  obtain ⟨y, rfl⟩ := (quotientMulEquiv p I).surjective x
  have h : quotientRingEquiv p hIJ (quotientMulEquiv p I y) = quotientMulEquiv p J y := by
    ext n
    simp
  rw [h, ← coeff_zero_symm_quotientMulEquiv, ← coeff_zero_symm_quotientMulEquiv,
    MulEquiv.symm_apply_apply, MulEquiv.symm_apply_apply]

end QuotientRingEquiv

end Perfection

namespace PerfectionMap

/-- Reduction of an adically complete perfect ring to a characteristic-{lean}`p` quotient is a
perfection map. Every Frobenius-compatible sequence in $`R / I` is the reduction of the iterated
{lean}`p`-power roots of a unique element of {lean}`R`. -/
theorem of_isAdicComplete {R : Type*} [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p]
    [PerfectRing R p] (I : Ideal R) [CharP (R ⧸ I) p] [IsAdicComplete I R] :
    PerfectionMap p (Ideal.Quotient.mk I) := by
  let e := (PerfectionMap.id p R).equiv.toMulEquiv.trans (Perfection.quotientMulEquiv p I)
  have he : ⇑(Perfection.lift p R (R ⧸ I) (Ideal.Quotient.mk I)) = ⇑e := by
    funext x
    apply Perfection.ext
    intro n
    simp [e, PerfectionMap.equiv_apply, Perfection.coeff_lift_apply,
      Perfection.coeffMonoidHom_eq_coeff]
  exact PerfectionMap.mk'
    (RingEquiv.ofBijective _ (he.symm ▸ e.bijective)) rfl

end PerfectionMap

namespace PreTilt

variable {A : Type*} [CommRing A] {p : ℕ} [hp : Fact p.Prime] [hpu : Fact ¬IsUnit (p : A)]
  [IsAdicComplete (span {(p : A)}) A]

/-- *{lean}`PreTilt A p` is $`(\varpi)`-adically complete.* If {lean}`ϖ : PreTilt A p` has
{lean}`ϖ.untilt ∣ p` and {lean}`A` is {lean}`(ϖ.untilt)`-adically complete, then {lean}`PreTilt A p`
is $`(\varpi)`-adically complete and separated. -/
theorem isAdicComplete_span_singleton {ϖ : PreTilt A p} (hdvd : ϖ.untilt ∣ (p : A))
    [IsAdicComplete (span {ϖ.untilt}) A] : IsAdicComplete (span {ϖ}) (PreTilt A p) := by
  have : Nontrivial A := ⟨⟨p, 1, fun h ↦ hpu.out (h ▸ isUnit_one)⟩⟩
  set J : Ideal A := span {ϖ.untilt}
  have hJ : J ≠ ⊤ :=
    mt span_singleton_eq_top.mp (IsAdicComplete.not_isUnit_of_mem (mem_span_singleton_self _))
  have : Nontrivial (A ⧸ J) := Ideal.Quotient.nontrivial_iff.mpr hJ
  have : CharP (A ⧸ J) p := (CharP.charP_iff_prime_eq_zero hp.out).mpr <| by
    rw [← map_natCast (Ideal.Quotient.mk J), Ideal.Quotient.eq_zero_iff_mem]
    exact mem_span_singleton.mpr hdvd
  have hle : span {(p : A)} ≤ J :=
    span_le.mpr (Set.singleton_subset_iff.mpr (mem_span_singleton.mpr hdvd))
  let e : PreTilt A p ≃+* Perfection (A ⧸ J) p :=
    equivPerfection.trans (Perfection.quotientRingEquiv p hle)
  have he0 : Perfection.coeff (A ⧸ J) p 0 (e ϖ) = 0 := by
    simp only [e, RingEquiv.trans_apply, Perfection.coeff_quotientRingEquiv, coeff_equivPerfection,
      ← PreTilt.mk_untilt_eq_coeff_zero, Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem]
    exact mem_span_singleton_self _
  have hc : IsAdicComplete (span {e ϖ}) (Perfection (A ⧸ J) p) :=
    Perfection.isAdicComplete_span_singleton_of_coeff_zero_eq_zero he0
  have hmap : (span {ϖ}).map (e : PreTilt A p →+* Perfection (A ⧸ J) p) = span {e ϖ} := by
    rw [Ideal.map_span, Set.image_singleton, RingHom.coe_coe]
  exact (IsAdicComplete.congr_ringEquiv (span {ϖ}) e).mp (hmap.symm ▸ hc)

/-- *{lean}`PreTilt A p` is $`(\varpi)`-adically complete when a positive power of {lean}`ϖ.untilt`
divides {lean}`p`.* -/
theorem isAdicComplete_span_singleton_of_pow_dvd {ϖ : PreTilt A p} {k : ℕ} [NeZero k]
    (hdvd : ϖ.untilt ^ k ∣ (p : A)) [IsAdicComplete (span {ϖ.untilt}) A] :
    IsAdicComplete (span {ϖ}) (PreTilt A p) :=
  isAdicComplete_span_singleton ((dvd_pow_self _ (NeZero.ne k)).trans hdvd)

/-- *{lean}`PreTilt A p` is $`(\varpi)`-adically complete when {lean}`p` divides a power of
{lean}`ϖ.untilt`.* Then the zeroth coordinate of some power $`\varpi^n` vanishes, so the tilt is
$`(\varpi^n)`-adically complete, and the $`(\varpi)`-adic and $`(\varpi^n)`-adic filtrations are
cofinal. Unlike {name}`PreTilt.isAdicComplete_span_singleton`, no completeness of {lean}`A` beyond
the {lean}`p`-adic one is used. -/
theorem isAdicComplete_span_singleton_of_dvd_untilt_pow {ϖ : PreTilt A p} {n : ℕ}
    (hdvd : (p : A) ∣ ϖ.untilt ^ n) : IsAdicComplete (span {ϖ}) (PreTilt A p) := by
  -- `n = 0` would make `p` a unit.
  have hn : n ≠ 0 := by
    rintro rfl
    exact hpu.out (isUnit_of_dvd_one (by simpa using hdvd))
  have h0 : PreTilt.coeff 0 (ϖ ^ n) = 0 := by
    rw [← PreTilt.mk_untilt_eq_coeff_zero, map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact mem_span_singleton.mpr hdvd
  have : IsAdicComplete (span {ϖ ^ n}) (PreTilt A p) :=
    Perfection.isAdicComplete_span_singleton_of_coeff_zero_eq_zero h0
  exact .of_span_singleton_pow_eq hn rfl

end PreTilt

namespace IsAdicComplete

variable {p : ℕ} [hp : Fact p.Prime] {S : Type*} [CommRing S] {I J : Ideal S} [IsAdicComplete I S]
  {M : Type*} [CommMonoid M] [PerfectRing M p]

/-- The case $`J = I` of {forward}`IsAdicComplete.bijective_mk_comp_monoidHom`: through
{name}`Perfection.liftMonoidHom`, it is Mathlib's {name}`Perfection.quotientMulEquiv`. -/
private theorem bijective_mk_comp_monoidHom_self (hpI : (p : S) ∈ I) :
    Function.Bijective fun f : M →* S ↦ (Ideal.Quotient.mk I : S →* S ⧸ I).comp f := by
  rcases subsingleton_or_nontrivial S with hS | hS
  · -- Over the zero ring, both sets of monoid maps are singletons.
    have : Subsingleton (S ⧸ I) := Ideal.Quotient.mk_surjective.subsingleton
    exact ⟨fun f g _ ↦ MonoidHom.ext fun _ ↦ Subsingleton.elim _ _,
      fun ψ ↦ ⟨1, MonoidHom.ext fun _ ↦ Subsingleton.elim _ _⟩⟩
  have hI : I ≠ ⊤ := (Ideal.ne_top_iff_one I).mpr fun h ↦ not_isUnit_of_mem h isUnit_one
  have : Nontrivial (S ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hI
  have : CharP (S ⧸ I) p := (CharP.charP_iff_prime_eq_zero hp.out).mpr <| by
    rwa [← map_natCast (Ideal.Quotient.mk I), Ideal.Quotient.eq_zero_iff_mem]
  let e : (M →* S) ≃ (M →* S ⧸ I) :=
    ((Perfection.liftMonoidHom p M S).toEquiv.trans
      (MulEquiv.monoidHomCongrRightEquiv (Perfection.quotientMulEquiv p I))).trans
      (Perfection.liftMonoidHom p M (S ⧸ I)).symm.toEquiv
  convert e.bijective using 1
  funext f
  ext x
  simp [e]

/-- *Monoid maps out of a perfect monoid into a complete ring.* Let {lean}`S` be {lean}`I`-adically
complete, and let $`J \supseteq I` be an ideal containing {lean}`p` with $`x^p \in I` for every
$`x \in J`. For a commutative monoid {lean}`M` on which $`x \mapsto x^p` is bijective, composition
with $`S \to S / J` is a bijection from monoid maps {lean}`M →* S` to monoid maps
{lean}`M →* S ⧸ J`: every monoid map {lean}`M →* S ⧸ J` has exactly one multiplicative lift to
{lean}`S`. For $`J = I` the lift takes values in Teichmüller representatives
({name}`Perfection.teichmuller₀`). -/
theorem bijective_mk_comp_monoidHom (hpJ : (p : S) ∈ J) (hIJ : I ≤ J)
    (hJ : ∀ x ∈ J, x ^ p ∈ I) :
    Function.Bijective fun f : M →* S ↦ (Ideal.Quotient.mk J : S →* S ⧸ J).comp f := by
  -- `p ^ p ∈ I`, so `S` is also complete along `I ⊔ (p)`, which contains `p` and lies in `J`.
  have : IsAdicComplete (I ⊔ span {(p : S)}) S := .sup_span_singleton_of_pow_mem (hJ _ hpJ)
  have hpI : (p : S) ∈ I ⊔ span {(p : S)} := mem_sup_right (mem_span_singleton_self _)
  convert (Ideal.bijective_factor_comp_monoidHom hpI (fun x hx ↦ mem_sup_left (hJ x hx))
    (sup_le hIJ ((span_singleton_le_iff_mem _).mpr hpJ))).comp
    (bijective_mk_comp_monoidHom_self (M := M) hpI) using 1
  funext f
  ext x
  simp

end IsAdicComplete

end
