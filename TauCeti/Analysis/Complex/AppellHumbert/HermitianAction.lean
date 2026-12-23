/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.ZLattice.Basic
public import TauCeti.Analysis.Complex.AppellHumbert.Positive
public import TauCeti.Analysis.Complex.AppellHumbert.Translation
import TauCeti.Algebra.Module.ZLattice.ComapIndex
import TauCeti.Analysis.Complex.AppellHumbert.Translation.CharacterSum
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Complex tori with a Hermitian action

Let $`V` be a complex normed space and $`L \subseteq V` an arbitrary subgroup; when $`V` is
finite-dimensional and $`L` is a full lattice, $`V / L` is a complex torus with period lattice $`L`.
A *Hermitian action* for $`(V, L)` ({forward}`TauCeti.IsHermitianAction`) consists of a ring $`R`,
not necessarily commutative, with an involution {name}`star` (a {name}`StarRing`), a ring
homomorphism $`F` from $`R` to the continuous complex linear endomorphisms with
$`F (a) L \subseteq L`, a positive definite Hermitian form $`B` on $`V` (continuous, real
linear in the first and complex linear in the second variable) whose Riemann form is integral on
$`L`, such that $`F(\operatorname{star}(a))` is the adjoint of $`F(a)` for $`B`, and an element
$`\beta \in R` with {forward_lean}`star β = 1 - β`.

The map $`b = F (\beta)` then satisfies $`E(b(u), w) + E(u, b(w)) = E(u, w)` for the Riemann form
$`E (u, v) = \operatorname{Im} (B (v, u) - B (u, v)) / 2\pi` and maps $`L` into itself, so $`B` with
the canonical multiplier $`\chi(l) = \exp(\pi i E(l, b(l)))` of $`b` is an Appell–Humbert datum
({forward}`TauCeti.IsHermitianAction.appellHumbertData`), whose theta functions are the entire
functions fixed by the normalised translations $`N_l`, $`l \in L`
({forward}`TauCeti.IsHermitianAction.mem_thetaSpace_appellHumbertData_iff`). An entire function on
which each $`N_l` acts by $`\psi (l)`, for a unitary character $`\psi` of $`L`, is a theta function
of the datum twisted by $`\psi` ({forward}`TauCeti.IsHermitianAction.mem_thetaSpace_add_ofAddChar`).
For this datum:

* the Riemann form is positive ({forward}`TauCeti.IsHermitianAction.isPositive`) and
  $`\chi (l)^2 = 1` for $`l \in L` ({forward}`TauCeti.IsHermitianAction.semichar_apply_sq_eq_one`),
  so the datum is of ample type ({forward}`TauCeti.IsHermitianAction.isAmpleType`); its positive
  multiples $`n \cdot B` are again forms of Hermitian actions
  ({forward}`TauCeti.IsHermitianAction.nsmul`), and when $`R` is commutative so are its pull-backs
  $`B(F(c) \cdot, F(c) \cdot)` along injective $`F(c)`
  ({forward}`TauCeti.IsHermitianAction.pullbackForm`); $`F(\operatorname{star}(a))` is the adjoint
  of $`F(a)` for it ({forward}`TauCeti.IsHermitianAction.riemannForm_apply_map`);
* for $`a \in R`, the preimage $`a^{-1} L = \{y : F(a) y \in L\}` contains $`L`, and when $`V` is
  finite-dimensional and $`L` is a full lattice,
  $`\operatorname{Nat.card}(a^{-1} L / L) = |\det F(a)|^2 = \det F(a) \cdot \overline{\det F(a)}`:
  this is
  {name}`ZLattice.natCard_quotient_comap_eq_normSq_det` applied to $`L` and to the map
  $`l, hl \mapsto` {forward}`TauCeti.IsHermitianAction.map_mem` of $`h`, $`a`, $`hl` together with
  {name}`Complex.mul_conj`. It is the index of $`L` in $`a^{-1} L` when $`F(a)` is invertible
  ({name}`ZLattice.finite_quotient_comap_of_injective` /
  {forward}`TauCeti.IsHermitianAction.finite_quotient`); otherwise the quotient is infinite and both
  sides are $`0`;
* for $`f` fixed by the $`N_{F (a) l}`, $`l \in L`, and a character $`\xi` of $`a^{-1} L / L`, the
  character-weighted {name}`finsum` $`s = \sum_{k \in a^{-1} L / L} \xi(-k) N_{F(a) k} f` satisfies
  $`N_{F (a) y} s = \xi (y) s` for $`y \in a^{-1} L`, so it is an eigenvector when it is nonzero
  ({forward}`TauCeti.IsHermitianAction.normalizedTranslate_finsum_eq_smul`). The summand does not
  depend on the representative $`k`. With $`\xi = 1`, the plain sum of the $`N_{F (a) k} f` is fixed
  by every $`N_{F (a) v}` with $`F (a) v \in L`
  ({forward}`TauCeti.IsHermitianAction.normalizedTranslate_sum_normalizedTranslate_eq`);
* on theta functions, $`\sum_{k \in c^{-1} L / L} N_{F c k} (N_w t)` is
  $`\sum_k \exp(2\pi i E(w, F(c) k))` times $`N_w t`
  ({forward}`TauCeti.IsHermitianAction.sum_normalizedTranslate_eq_smul`); when $`F(c)` is onto $`L`
  and $`F(\operatorname{star}(c), w) \in L`, a nonzero such sum forces $`w \in L^\perp`
  ({forward}`TauCeti.IsHermitianAction.mem_dualSubmodule_of_sum_normalizedTranslate_ne_zero`);
  hence, for $`c` coprime to $`\operatorname{star}(c)` with $`F(\operatorname{star}(c))` trivial on
  $`L^\perp / L`, the sum with $`w = F(c) z` vanishes for $`z \ne 0` in
  $`\operatorname{star}(c)^{-1} L / L`
  ({forward}`TauCeti.IsHermitianAction.sum_normalizedTranslate_eq_zero`).

The {name}`finsum` fact holds for any Appell–Humbert datum, any continuous complex linear $`b` with
the adjoint-half law and $`E(b(l), m)` integral on $`L`, and any additive $`A`, in place of
$`F (\beta)` and $`F(a)`, with $`\xi` a character of $`A^{-1} L / (A^{-1} L \cap L)`
({name}`TauCeti.AppellHumbertData.normalizedTranslate_map_eq_of_sub_mem`,
{name}`TauCeti.AppellHumbertData.normalizedTranslate_finsum_eq_smul`); when $`A L \subseteq L`, as
for $`F(a)`, that quotient is $`A^{-1} L / L`. The {name}`finsum` is the ordinary weighted sum when
$`a^{-1} L / L` is finite, which holds when $`V` is finite-dimensional, $`L` is discrete and $`F(a)`
is invertible, and it is $`0` when the quotient is infinite.

Finally, for subgroups $`L`, $`M` of $`V`, a function $`q` on $`M / (M \cap L)` with
$`q(x) = \exp(B(x, T(x)))` for a biadditive $`B` and an additive $`T` has
$`(\textstyle\sum^{\mathrm{f}} q)^4 = (\textstyle\sum^{\mathrm{f}} \operatorname{conj} q)^4`
({name (scope := "TauCeti.LinearAlgebra.FiniteBilinearModule.GaussSum.QuadraticExp")}`TauCeti.finsum_pow_four_eq_finsum_conj_pow_four_of_eq_exp_form`,
which needs no Hermitian action); the case of interest is $`M = a^{-1} L = \{y : F(a) y \in L\}` for
some $`a \in R` and $`T = F(r)` for some $`r \in R`.

The Riemann form here is the one of {name}`TauCeti.AppellHumbertData`,
$`E = \operatorname{Im} (B (v, u) - B (u, v)) / 2\pi`, and positivity means $`E(i u, u) > 0`. With
the opposite convention $`E_B (u, v) = \operatorname{Im} (B (u, v) - B (v, u)) / 2\pi = -E (u, v)`,
the canonical multiplier $`\exp(\pi i E_B(b(x), x))` is the same function $`\exp(\pi i E(x, b(x)))`,
and positivity $`E_B(u, i u) > 0` is the same condition.

## Main declarations

* {forward}`TauCeti.IsHermitianAction`: a Hermitian action of a ring with involution for a subgroup
  $`L` of $`V` (on the complex torus $`V / L` when $`L` is a full lattice in finite dimension).
* {forward}`TauCeti.IsHermitianAction.appellHumbertData`: its Appell–Humbert datum
  $`(B, \chi_{F (\beta)})`.
* {forward}`TauCeti.IsHermitianAction.isPositive`,
  {forward}`TauCeti.IsHermitianAction.semichar_apply_sq_eq_one`,
  {forward}`TauCeti.IsHermitianAction.isAmpleType`, {forward}`TauCeti.IsHermitianAction.nsmul`,
  {forward}`TauCeti.IsHermitianAction.mem_thetaSpace_add_ofAddChar`,
  {forward}`TauCeti.IsHermitianAction.riemannForm_apply_map`.
* {forward}`TauCeti.IsHermitianAction.pullbackForm`: for a commutative ring, the pull-back
  $`B(F(c) \cdot, F(c) \cdot)` of the form along an injective $`F(c)` is again a form of a Hermitian
  action.
* {forward}`TauCeti.IsHermitianAction.apply_map_star_apply_map_star`: when $`a` commutes with
  $`\operatorname{star}(a)`,
  $`B(F(\operatorname{star}(a), u), F(\operatorname{star}(a), v)) = B(F(a, u), F(a, v))`. For a
  commutative ring, {forward}`TauCeti.IsHermitianAction.riemannForm_apply_map_star_apply_map_star`
  gives the same for the multiplier term $`E(u, F(\beta, u))`.
* {forward}`TauCeti.IsHermitianAction.normalizedTranslate_finsum_eq_smul`: the character-weighted
  {name}`finsum` of translates transforms by $`\xi` (an eigenvector when nonzero), a case of
  {name}`TauCeti.AppellHumbertData.normalizedTranslate_finsum_eq_smul`.

## References

* Hermitian actions and these statements appear in Lib/Shimura/GoodReduction/GaussSums of the folder
  grh of https://github.com/lsernau/grh-lean at commit 72fead102f663d5c7a407964a13dc0cf9d977207 (the
  source's structure IsHermitianAction, its lemma isAppellHumbert, its cardinality lemma for the
  multiplicative kernel, its eigenvector lemma for character-weighted sums of normalised shifts, its
  lemma comparing fourth powers of a sum and of its conjugate).
  {forward}`TauCeti.IsHermitianAction.pullbackForm` is adapted from the private source lemma for
  pulled-back forms (file
  [src/Lib/Shimura/GoodReduction/MultiplicativeNorm.lean][MultiplicativeNorm]) at the same commit
  (Apache 2.0, Copyright 2026 Anthropic, PBC), with $`c \ne 0` in a domain finite over $`\mathbb{Z}`
  replaced by the injectivity of $`F(c)`.
  {forward}`TauCeti.IsHermitianAction.normalizedTranslate_map_star_comp_symm` is adapted from the
  source's lemma on normalised shifts composed with an inverse in the same file and commit, with an
  explicit continuous $`\mathbb{C}`-linear equivalence $`e` of $`V` representing
  $`F(\operatorname{star}(c))`.
  {forward}`TauCeti.IsHermitianAction.mem_dualSubmodule_of_sum_normalizedTranslate_ne_zero` and
  {forward}`TauCeti.IsHermitianAction.sum_normalizedTranslate_eq_zero` are adapted from the source's
  vanishing lemma for sums of normalised shifts in the same file and commit, with the inverse of
  $`F(c)` replaced by the surjectivity of $`F(c)` onto $`L`.
* C. Birkenhake, H. Lange, _Complex Abelian Varieties_, 2nd ed., Grundlehren 302, Springer, 2004,
  Chapters 2 and 3 (factors of automorphy, canonical factors).

[MultiplicativeNorm]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Shimura/GoodReduction/MultiplicativeNorm.lean
-/

public section

open Complex ComplexConjugate
open scoped Real

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {L : Submodule ℤ V}

variable {R : Type*} [Ring R] [StarRing R]

variable (L) in
/-- A *Hermitian action* for a subgroup {lean}`L` of {lean}`V` (on the complex torus $`V / L` when
{lean}`V` is finite-dimensional and {lean}`L` is a full lattice) of a ring {lean}`R` with involution
{name}`star`: a ring homomorphism {lean}`F` from {lean}`R` to the continuous complex linear
endomorphisms of {lean}`V` with $`F (a) L \subseteq L`, a positive definite Hermitian form
{lean}`B : V →L[ℝ] V →L[ℂ] ℂ` (continuous, real linear in the first and complex linear in the second
variable) whose Riemann form $`E (l, m) = \operatorname{Im} (B (m, l) - B (l, m)) / 2\pi` is
integral on {lean}`L`, such that $`F(\operatorname{star}(a))` is the adjoint of $`F(a)` for
{lean}`B`, and an element {lean}`β` with {lean}`star β = 1 - β`. -/
structure IsHermitianAction (F : R →+* (V →L[ℂ] V)) (B : V →L[ℝ] V →L[ℂ] ℂ) (β : R) : Prop where
  /-- Each {lean}`F (a)` maps {lean}`L` into itself. -/
  map_mem (a : R) {l : V} (hl : l ∈ L) : F a l ∈ L
  /-- {lean}`B` is Hermitian. -/
  conj_apply (u v : V) : conj (B u v) = B v u
  /-- {lean}`B` is positive definite. -/
  re_apply_self_pos {u : V} (hu : u ≠ 0) : 0 < (B u u).re
  /-- The Riemann form $`\operatorname{Im} (B (m, l) - B (l, m)) / 2\pi` of {lean}`B` is integral on
  {lean}`L`. -/
  exists_riemannForm_eq_intCast {l m : V} (hl : l ∈ L) (hm : m ∈ L) :
    ∃ n : ℤ, (B m l - B l m).im / (2 * π) = n
  /-- {lean}`F (star a)` is the adjoint of {lean}`F (a)` for {lean}`B`. -/
  apply_map (a : R) (u v : V) : B (F a u) v = B u (F (star a) v)
  /-- {lean}`star β = 1 - β`. -/
  star_eq : star β = 1 - β

namespace IsHermitianAction

variable {F : R →+* (V →L[ℂ] V)} {B : V →L[ℝ] V →L[ℂ] ℂ} {β : R}
  (h : IsHermitianAction L F B β)

include h

/-- A positive natural multiple of the form of a Hermitian action is again a form of a Hermitian
action, with the same {lean}`F` and {lean}`β`. -/
theorem nsmul {n : ℕ} (hn : n ≠ 0) : IsHermitianAction L F (n • B) β where
  map_mem := h.map_mem
  conj_apply u v := by simp [h.conj_apply]
  re_apply_self_pos hu := by
    simpa [nsmul_eq_mul] using mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))
      (h.re_apply_self_pos hu)
  exists_riemannForm_eq_intCast hl hm := by
    obtain ⟨k, hk⟩ := h.exists_riemannForm_eq_intCast hl hm
    refine ⟨n * k, ?_⟩
    simp only [_root_.smul_apply, nsmul_eq_mul, ← mul_sub, Int.cast_mul, Int.cast_natCast, ← hk]
    simp [mul_div_assoc]
  apply_map a u v := by simp [h.apply_map]
  star_eq := h.star_eq

/-- The real part of a Hermitian form is symmetric. -/
theorem re_apply_comm (u v : V) : (B u v).re = (B v u).re := by
  rw [← h.conj_apply u v, conj_re]

/-- The values $`B(u, u)` of a Hermitian form are real. -/
theorem im_apply_self (u : V) : (B u u).im = 0 := by
  have h0 := congrArg Complex.im (h.conj_apply u u)
  simp only [conj_im] at h0
  linarith

open scoped ComplexOrder in
/-- $`B(u, u)` is positive in the complex order for $`u \ne 0`. -/
theorem apply_self_pos {u : V} (hu : u ≠ 0) : (0 : ℂ) < B u u :=
  Complex.lt_def.mpr ⟨h.re_apply_self_pos hu, (h.im_apply_self u).symm⟩

/-- A Hermitian form is conjugate-linear in its first variable. -/
theorem apply_smul_left (c : ℂ) (u v : V) : B (c • u) v = conj c * B u v := by
  have h1 : conj (B (c • u) v) = conj (conj c * B u v) := by
    rw [h.conj_apply, map_smul, smul_eq_mul, map_mul, conj_conj, h.conj_apply]
  exact star_injective h1

/-- $`B (F (\beta) u, w) = B (u, w) - B (u, F (\beta) w)`, as {lean}`F (star β) = 1 - F (β)`. -/
private theorem apply_map_beta (u w : V) : B (F β u) w = B u w - B u (F β w) := by
  rw [h.apply_map, h.star_eq]
  simp

/-- {lean}`F (β)` is an adjoint half for the Riemann form: $`E(b(u), w) + E(u, b(w)) = E(u, w)`. -/
private theorem riemann_adj (u w : V) :
    (B w (F β u) - B (F β u) w).im / (2 * π) + (B (F β w) u - B u (F β w)).im / (2 * π) =
      (B w u - B u w).im / (2 * π) := by
  rw [h.apply_map_beta u w, h.apply_map_beta w u]
  simp only [sub_im]
  ring

/-- The Riemann form takes integer values at {lean}`(F (β) l, m)` for $`l, m \in L`. -/
private theorem riemann_int (l m : L) :
    ∃ k : ℤ, (B m (F β l) - B (F β l) m).im / (2 * π) = k :=
  h.exists_riemannForm_eq_intCast (h.map_mem β l.property) m.property

/-- The *Appell–Humbert datum of a Hermitian action*: the form {lean}`B` with the canonical
multiplier $`\chi(l) = \exp(\pi i E(l, F(\beta) l))` of {lean}`F (β)`
({name}`TauCeti.AppellHumbertData.ofCanonicalSemichar`). -/
noncomputable def appellHumbertData : AppellHumbertData L :=
  AppellHumbertData.ofCanonicalSemichar B h.re_apply_comm (F β) h.riemann_adj h.riemann_int

/-- The form of the datum of a Hermitian action is {lean}`B`. -/
@[simp]
theorem form_appellHumbertData : h.appellHumbertData.form = B :=
  AppellHumbertData.form_ofCanonicalSemichar _ _ _ _ _

/-- The semicharacter of the datum of a Hermitian action is the canonical multiplier
$`\chi(l) = \exp(\pi i E(l, F(\beta) l))` of {lean}`F (β)`. -/
theorem semichar_appellHumbertData_apply (l : L) :
    h.appellHumbertData.semichar l =
      Circle.exp (π * h.appellHumbertData.riemannForm l (F β l)) :=
  AppellHumbertData.semichar_ofCanonicalSemichar_eq_circleExp _ _ _ _ _ l

/-- The Riemann form of the datum of a Hermitian action is that of {lean}`B`. -/
@[simp]
theorem riemannForm_appellHumbertData_apply (u v : V) :
    h.appellHumbertData.riemannForm u v = (B v u - B u v).im / (2 * π) :=
  AppellHumbertData.riemannForm_ofCanonicalSemichar_apply _ _ _ _ _ u v

/-- {lean}`F (β)` is an adjoint half for the Riemann form of the datum:
$`E (F (\beta) u, w) + E (u, F (\beta) w) = E (u, w)`. -/
theorem riemannForm_apply_beta_add_eq_self (u w : V) :
    h.appellHumbertData.riemannForm (F β u) w + h.appellHumbertData.riemannForm u (F β w) =
      h.appellHumbertData.riemannForm u w := by
  simpa only [riemannForm_appellHumbertData_apply] using h.riemann_adj u w

/-- {lean}`F (star a)` is the adjoint of {lean}`F (a)` for the Riemann form of the datum:
$`E(F(a, u), v) = E(u, F(\operatorname{star}(a), v))`. -/
theorem riemannForm_apply_map (a : R) (u v : V) :
    h.appellHumbertData.riemannForm (F a u) v =
      h.appellHumbertData.riemannForm u (F (star a) v) := by
  simp only [riemannForm_appellHumbertData_apply]
  -- `B (v, F (a) u) = conj (B (F (a) u, v)) = conj (B (u, F (star a) v)) = B (F (star a) v, u)`.
  rw [← h.conj_apply (F a u) v, h.apply_map, h.conj_apply]

/-- When {lean}`a` commutes with {lean}`star a`, {lean}`F (star a)` and {lean}`F a` pull {lean}`B`
back to the same form:
$`B(F(\operatorname{star}(a), u), F(\operatorname{star}(a), v)) = B(F(a, u), F(a, v))`. -/
theorem apply_map_star_apply_map_star {a : R} (ha : Commute a (star a)) (u v : V) :
    B (F (star a) u) (F (star a) v) = B (F a u) (F a v) := by
  rw [h.apply_map, h.apply_map, star_star]
  simp only [← mul_apply_eq_comp, ← map_mul, ha.eq]

/-- The theta functions of the datum of a Hermitian action are the entire functions fixed by the
normalised translations $`N_l = \chi (l)^{-1} T_l`, $`l \in L`. -/
theorem mem_thetaSpace_appellHumbertData_iff {f : V → ℂ} :
    f ∈ h.appellHumbertData.thetaSpace ↔ Differentiable ℂ f ∧
      ∀ l : L, h.appellHumbertData.normalizedTranslate (F β) l f = f :=
  AppellHumbertData.mem_thetaSpace_ofCanonicalSemichar_iff _ _ _ _ _

/-- *The Riemann form of a Hermitian action is positive*: $`E(i u, u) = B(u, u) / \pi > 0` for
$`u \ne 0`. -/
theorem isPositive : h.appellHumbertData.IsPositive := by
  refine (AppellHumbertData.isPositive_iff _).mpr fun u hu ↦ ?_
  have hpos := h.re_apply_self_pos hu
  rw [riemannForm_appellHumbertData_apply, ← h.conj_apply u (I • u), (B u).map_smul, smul_eq_mul]
  simp only [sub_im, conj_im, mul_im, I_re, I_im, zero_mul, one_mul, zero_add, sub_neg_eq_add]
  positivity

/-- The form of a Hermitian action has positive Riemann form. -/
theorem hasPositiveRiemannForm : B.HasPositiveRiemannForm := by
  simpa only [AppellHumbertData.isPositive_iff_hasPositiveRiemannForm, form_appellHumbertData]
    using h.isPositive

/-- *The canonical multiplier of a Hermitian action squares to one* on {lean}`L`:
$`\chi(l)^2 = \exp(2\pi i E(l, F(\beta) l)) = 1`. -/
@[simp]
theorem semichar_apply_sq_eq_one (l : L) : h.appellHumbertData.semichar l ^ 2 = 1 :=
  AppellHumbertData.semichar_ofCanonicalSemichar_apply_sq_eq_one _ _ _ _ _ l

/-- Because {lean}`B` is Hermitian, the complex bilinear part of {lean}`h.appellHumbertData`
vanishes. -/
@[simp]
theorem complexBilinearPart_appellHumbertData : h.appellHumbertData.complexBilinearPart = 0 := by
  ext u v
  simp [AppellHumbertData.complexBilinearPart_apply, h.apply_smul_left, conj_I, ← mul_assoc]

/-- Because {lean}`B` is Hermitian, the Hermitian part of {lean}`h.appellHumbertData` is {lean}`B`.
-/
@[simp]
theorem hermitianPart_appellHumbertData : h.appellHumbertData.hermitianPart = B := by
  ext u v
  simp [AppellHumbertData.hermitianPart_apply]

/-- The difference $`B(v, u) - B(u, v)` is $`2\pi i` times the Riemann form of
{lean}`h.appellHumbertData`.
-/
theorem apply_sub_apply_eq (u v : V) :
    B v u - B u v = 2 * π * I * (h.appellHumbertData.riemannForm u v : ℂ) := by
  simpa only [h.form_appellHumbertData] using h.appellHumbertData.form_sub_form u v

/-- The inverse of the canonical semicharacter on $`l \in L` as an exponential of {lean}`B`:
$`\chi (l)^{-1} = \exp (B (l, F (\beta) l) - B (l, l) / 2)`. -/
theorem semichar_inv_eq_exp (l : L) :
    (h.appellHumbertData.semichar l : ℂ)⁻¹ = exp (B l (F β l) - B l l / 2) := by
  have h1 : (h.appellHumbertData.semichar l : ℂ) =
      exp (π * I * (h.appellHumbertData.riemannForm l (F β l) : ℂ)) := by
    rw [h.semichar_appellHumbertData_apply, Circle.coe_exp]
    congr 1; push_cast; ring
  rw [h1, ← exp_neg]
  congr 1
  linear_combination (1 / 2 : ℂ) * h.apply_sub_apply_eq (l : V) (F β l) -
    (1 / 2 : ℂ) * h.apply_map_beta l l

/-- Because the Riemann form of {lean}`B` is integral on {lean}`L`, shifting an exponent by
$`B(x, y) - B(y, x)` for $`x, y \in L` leaves {name}`exp` unchanged. -/
theorem exp_eq_of_mem_lattice {x y : V} {s t : ℂ} (hx : x ∈ L) (hy : y ∈ L)
    (hst : s = t + B x y - B y x) : exp s = exp t := by
  obtain ⟨k, hk⟩ := h.exists_riemannForm_eq_intCast hx hy
  have hsub : B y x - B x y = 2 * π * I * (k : ℂ) := by
    rw [h.apply_sub_apply_eq, h.riemannForm_appellHumbertData_apply, hk]
    push_cast
    ring
  rw [Complex.exp_eq_exp_iff_exists_int]
  exact ⟨-k, by push_cast; linear_combination hst - hsub⟩

/-- For an injective multiplication {lean}`F c`, the quotient $`c^{-1} L / L` is finite. -/
theorem finite_quotient [Module.Finite ℤ L] {c : R} (hc : Function.Injective (F c)) :
    Finite (ZLattice.comap ℂ L (F c : V →ₗ[ℂ] V) ⧸
      L.submoduleOf (ZLattice.comap ℂ L (F c : V →ₗ[ℂ] V))) :=
  ZLattice.finite_quotient_comap_of_injective ℂ L (fun _ hl ↦ h.map_mem c hl) hc

/-- An entire function {lean}`f` with $`N_l f = \psi (l) f` for every $`l \in L` and a unitary
character {lean}`ψ` of {lean}`L` is a theta function of the datum of the Hermitian action twisted by
{lean}`ψ`. -/
theorem mem_thetaSpace_add_ofAddChar {ψ : AddChar L Circle} {f : V → ℂ}
    (hf : Differentiable ℂ f)
    (hψ : ∀ l : L, h.appellHumbertData.normalizedTranslate (F β) l f = (ψ l : ℂ) • f) :
    f ∈ (h.appellHumbertData + AppellHumbertData.ofAddChar ψ).thetaSpace :=
  h.appellHumbertData.mem_thetaSpace_add_ofAddChar_of_normalizedTranslate
    h.semichar_appellHumbertData_apply hf hψ

/-- *The datum of a Hermitian action is of ample type*: its Riemann form is positive and its
semicharacter squares to one. -/
theorem isAmpleType : h.appellHumbertData.IsAmpleType :=
  ⟨h.isPositive, isOfFinOrder_iff_pow_eq_one.mpr
    ⟨2, two_pos, funext fun l ↦ by rw [Pi.pow_apply, h.semichar_apply_sq_eq_one, Pi.one_apply]⟩⟩

/-- *The character-weighted sum of translates is an eigenvector when nonzero.* For a Hermitian
action, $`a \in R` and $`a^{-1} L = \{y : F(a) y \in L\}`, let {lean}`f` be fixed by the normalised
translations $`N_{F (a) l}`, $`l \in L`, and {lean}`ξ` a character of $`a^{-1} L / L`. Then the
character-weighted {name}`finsum` $`s = \sum_{z \in a^{-1} L / L} \xi(-z) N_{F(a) k(z)} f`, for any
choice $`k (z) \in a^{-1} L` of representatives, satisfies $`N_{F (a) y} s = \xi (y) s` for every
$`y \in a^{-1} L` ({name}`TauCeti.AppellHumbertData.normalizedTranslate_finsum_eq_smul`). The
{name}`finsum` is the ordinary weighted sum when $`a^{-1} L / L` is finite and $`0` when it is
infinite. -/
theorem normalizedTranslate_finsum_eq_smul {a : R} {f : V → ℂ}
    (hf : ∀ l ∈ L, h.appellHumbertData.normalizedTranslate (F β) (F a l) f = f)
    (ξ : AddChar (ZLattice.comap ℂ L (F a : V →ₗ[ℂ] V) ⧸
      L.submoduleOf (ZLattice.comap ℂ L (F a : V →ₗ[ℂ] V))) ℂ)
    (k : ZLattice.comap ℂ L (F a : V →ₗ[ℂ] V) ⧸
      L.submoduleOf (ZLattice.comap ℂ L (F a : V →ₗ[ℂ] V)) → ZLattice.comap ℂ L (F a : V →ₗ[ℂ] V))
    (hk : ∀ z, Submodule.Quotient.mk (k z) = z) (y : ZLattice.comap ℂ L (F a : V →ₗ[ℂ] V)) :
    h.appellHumbertData.normalizedTranslate (F β) (F a y)
        (∑ᶠ z, ξ (-z) • h.appellHumbertData.normalizedTranslate (F β) (F a (k z)) f) =
      ξ (Submodule.Quotient.mk y) •
        ∑ᶠ z, ξ (-z) • h.appellHumbertData.normalizedTranslate (F β) (F a (k z)) f :=
  -- `a⁻¹ L = ZLattice.comap ℂ L (F a)` is by definition the preimage of `L` under the underlying
  -- `ℤ`-linear map of `F a`.
  AppellHumbertData.normalizedTranslate_finsum_eq_smul (A := (F a : V →ₗ[ℂ] V).restrictScalars ℤ)
    h.riemannForm_apply_beta_add_eq_self
    (fun l m ↦ h.appellHumbertData.exists_riemannForm_eq_intCast ⟨F β l, h.map_mem β l.property⟩ m)
    (fun l hl _ ↦ hf l hl) ξ k hk y

/-- On {lean}`h.appellHumbertData.thetaSpace`, normalised translations by elements of $`a + L`
(for $`a \in L^\perp`) depend only on the coset of {lean}`a` modulo {lean}`L`. -/
theorem normalizedTranslate_eq_of_sub_mem_of_mem_thetaSpace {a y : V}
    (ha : a ∈ h.appellHumbertData.riemannForm.dualSubmodule L) (hy : y - a ∈ L)
    {s : V → ℂ} (hs : s ∈ h.appellHumbertData.thetaSpace) :
    h.appellHumbertData.normalizedTranslate (F β) y s =
      h.appellHumbertData.normalizedTranslate (F β) a s :=
  -- `F (β) a` is dual to `L`, as `E (F (β) a, l) = E (a, F (star β) l)` and `F (star β) L ⊆ L`
  h.appellHumbertData.normalizedTranslate_eq_of_sub_mem h.riemannForm_apply_beta_add_eq_self
    ((LinearMap.BilinForm.mem_dualSubmodule _).mpr fun l hl ↦ by
      rw [h.riemannForm_apply_map]
      exact ha _ (h.map_mem (star β) hl))
    hy ((h.mem_thetaSpace_appellHumbertData_iff.mp hs).2 ⟨y - a, hy⟩)

section TranslateSums

local notation "N" => h.appellHumbertData.normalizedTranslate (F β)

/-- If {lean}`s` is fixed by the $`N_{F (a) l}`, $`l \in L`, then the sum
$`\sum_{k : a^{-1} L / L} N_{F(a) k} s` is fixed by $`N_{F (a) v}` for every {lean}`v` with
{lean}`F (a) v ∈ L`. -/
theorem normalizedTranslate_sum_normalizedTranslate_eq {a : R}
    [Fintype (ZLattice.comap ℂ L (F a : V →ₗ[ℂ] V) ⧸
      L.submoduleOf (ZLattice.comap ℂ L (F a : V →ₗ[ℂ] V)))]
    {s : V → ℂ} (hs : ∀ l ∈ L, N (F a l) s = s) {v : V} (hv : F a v ∈ L) :
    N (F a v) (∑ k : ZLattice.comap ℂ L (F a : V →ₗ[ℂ] V) ⧸
        L.submoduleOf (ZLattice.comap ℂ L (F a : V →ₗ[ℂ] V)), N (F a k.out) s) =
      ∑ k : ZLattice.comap ℂ L (F a : V →ₗ[ℂ] V) ⧸
        L.submoduleOf (ZLattice.comap ℂ L (F a : V →ₗ[ℂ] V)), N (F a k.out) s := by
  have hmem : v ∈ ZLattice.comap ℂ L (F a : V →ₗ[ℂ] V) := by
    rw [← SetLike.mem_coe, ZLattice.coe_comap, Set.mem_preimage]
    simpa using hv
  have hfs := h.normalizedTranslate_finsum_eq_smul hs (1 : AddChar _ ℂ) Quotient.out
    Quotient.out_eq' ⟨v, hmem⟩
  -- With `ξ = 1`, each `ξ (-z) • _` simplifies by `one_apply` and `one_smul`.
  simpa only [one_apply, one_smul, finsum_eq_sum_of_fintype] using hfs

/-- On a theta function {lean}`t`, $`N_u` with $`u \in L` acts on $`N_v t` by the phase
$`\exp(2\pi i E(v, u))`. -/
theorem normalizedTranslate_normalizedTranslate_of_mem_thetaSpace {t : V → ℂ}
    (ht : t ∈ h.appellHumbertData.thetaSpace) {u : V} (hu : u ∈ L) (v : V) :
    N u (N v t) = (Circle.exp (2 * π * h.appellHumbertData.riemannForm v u) : ℂ) • N v t := by
  rw [h.appellHumbertData.normalizedTranslate_normalizedTranslate_eq_smul_swap,
    (h.mem_thetaSpace_appellHumbertData_iff.mp ht).2 ⟨u, hu⟩]

/-- On {lean}`t ∈ h.appellHumbertData.thetaSpace`, summing $`N_{F(c) \hat k}` (with $`\hat k` the
chosen representative of $`k`) over $`k \in c^{-1} L / L` applied to $`N_w t` scales $`N_w t` by the
character sum $`\sum_k \exp(2\pi i E(w, F(c) \hat k))`. -/
theorem sum_normalizedTranslate_eq_smul (c : R) (w : V)
    {t : V → ℂ} (ht : t ∈ h.appellHumbertData.thetaSpace)
    [Fintype (ZLattice.comap ℂ L (F c : V →ₗ[ℂ] V) ⧸
      L.submoduleOf (ZLattice.comap ℂ L (F c : V →ₗ[ℂ] V)))] :
    ∑ k : ZLattice.comap ℂ L (F c : V →ₗ[ℂ] V) ⧸
        L.submoduleOf (ZLattice.comap ℂ L (F c : V →ₗ[ℂ] V)), N (F c k.out) (N w t) =
      (∑ k : ZLattice.comap ℂ L (F c : V →ₗ[ℂ] V) ⧸
        L.submoduleOf (ZLattice.comap ℂ L (F c : V →ₗ[ℂ] V)),
        (Circle.exp (2 * π * h.appellHumbertData.riemannForm w (F c k.out)) : ℂ)) • N w t := by
  rw [Finset.sum_smul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  exact h.normalizedTranslate_normalizedTranslate_of_mem_thetaSpace ht (u := F c k.out)
    k.out.property w

/-- If every $`l \in L` is $`F(c) v` for some $`v`, {lean}`F (star c) w ∈ L`, and the sum
$`\sum_{k : c^{-1} L / L} N_{F(c) \hat k}(N_w t)(x)`, with $`\hat k` the chosen representative of
$`k`, is nonzero for some {lean}`t ∈ h.appellHumbertData.thetaSpace` and $`x : V`, then {lean}`w`
lies in the dual lattice $`L^\perp`. -/
theorem mem_dualSubmodule_of_sum_normalizedTranslate_ne_zero {c : R}
    (hsurj : ∀ l ∈ L, ∃ v, F c v = l) {w : V} (hkilled : F (star c) w ∈ L)
    {t : V → ℂ} (ht : t ∈ h.appellHumbertData.thetaSpace)
    [Fintype (ZLattice.comap ℂ L (F c : V →ₗ[ℂ] V) ⧸
      L.submoduleOf (ZLattice.comap ℂ L (F c : V →ₗ[ℂ] V)))]
    {x : V}
    (hne : ∑ k : ZLattice.comap ℂ L (F c : V →ₗ[ℂ] V) ⧸
        L.submoduleOf (ZLattice.comap ℂ L (F c : V →ₗ[ℂ] V)),
      N (F c k.out) (N w t) x ≠ 0) :
    w ∈ h.appellHumbertData.riemannForm.dualSubmodule L := by
  have hfixed (l : V) (hl : l ∈ L) : N (F c l) (N w t) = N w t := by
    -- `E (w, F c l) = E (F (star c) w, l)` is an integer since both entries lie in `L`.
    have hph : Circle.exp (2 * π * h.appellHumbertData.riemannForm w (F c l)) = 1 := by
      rw [← star_star c, ← h.riemannForm_apply_map]
      exact h.appellHumbertData.circleExp_two_pi_mul_riemannForm_eq_one ⟨_, hkilled⟩ ⟨l, hl⟩
    rw [h.appellHumbertData.normalizedTranslate_comm_of_exp_riemannForm_eq_one (F β) hph,
      (h.mem_thetaSpace_appellHumbertData_iff.mp ht).2 ⟨F c l, h.map_mem c hl⟩]
  have hsum_eq := h.sum_normalizedTranslate_eq_smul c w ht
  rw [← h.appellHumbertData.riemannChar_eq_one_iff]
  ext ⟨l, hl⟩
  obtain ⟨v, hv⟩ := hsurj l hl
  have hfs := h.normalizedTranslate_sum_normalizedTranslate_eq hfixed (hv ▸ hl)
  rw [hv, hsum_eq, map_smul,
    h.normalizedTranslate_normalizedTranslate_of_mem_thetaSpace ht hl] at hfs
  have hval := congrFun hfs x
  rw [← Finset.sum_apply, hsum_eq, Pi.smul_apply, smul_eq_mul] at hne
  simp only [Pi.smul_apply, smul_eq_mul] at hval
  have hcoe : (Circle.exp (2 * π * h.appellHumbertData.riemannForm w l) : ℂ) = 1 :=
    (mul_eq_right₀ hne).mp (by linear_combination hval)
  rw [AppellHumbertData.riemannChar_apply, one_apply]
  exact hcoe.trans Circle.coe_one.symm

end TranslateSums

end IsHermitianAction

/-! ### Pull-backs along the multiplications of a commutative ring -/

section CommRing

namespace IsHermitianAction

variable {S : Type*} [CommRing S] [StarRing S] {F : S →+* (V →L[ℂ] V)} {B : V →L[ℝ] V →L[ℂ] ℂ}
  {β : S}

/-- *The pull-back of a Hermitian action form along an injective multiplication.* If {lean}`F c` is
injective, the form $`c^* B(u, w) = B(F(c) u, F(c) w)` is again a Hermitian form for the action
{lean}`F`, with the same {lean}`β`. -/
theorem pullbackForm (h : IsHermitianAction L F B β) {c : S} (hc : Function.Injective (F c)) :
    IsHermitianAction L F (B.pullbackForm (F c)) β where
  map_mem := h.map_mem
  conj_apply u v := by simp [h.conj_apply]
  re_apply_self_pos hu := by
    simpa using h.re_apply_self_pos fun h0 ↦ hu (hc (h0.trans (map_zero (F c)).symm))
  exists_riemannForm_eq_intCast hl hm := by
    simpa using h.exists_riemannForm_eq_intCast (h.map_mem c hl) (h.map_mem c hm)
  apply_map a u v := by
    simp only [ContinuousLinearMap.pullbackForm_apply, F.map_apply_map_comm c, h.apply_map]
  star_eq := h.star_eq

/-- For a commutative ring, {lean}`F (star c)` and {lean}`F c` give the same Riemann-form term
$`E(u, F(\beta, u))` of the multiplier:
$`E(F(\operatorname{star}(c), u), F(\beta, F(\operatorname{star}(c), u))) = E(F(c, u), F(\beta, F(c, u)))`.
-/
theorem riemannForm_apply_map_star_apply_map_star (h : IsHermitianAction L F B β) (c : S)
    (u : V) :
    h.appellHumbertData.riemannForm (F (star c) u) (F β (F (star c) u)) =
      h.appellHumbertData.riemannForm (F c u) (F β (F c u)) := by
  rw [F.map_apply_map_comm β (star c), F.map_apply_map_comm β c]
  simp [riemannForm_appellHumbertData_apply,
    h.apply_map_star_apply_map_star (Commute.all c (star c))]

/-- Translating $`f \circ F c \circ e^{-1}` by {lean}`F (star c) w` (where {lean}`e` represents
{lean}`F (star c)`) gives the translate of {lean}`f` by {lean}`F c w`, composed with
$`F c \circ e^{-1}`. -/
theorem normalizedTranslate_map_star_comp_symm (h : IsHermitianAction L F B β) {c : S}
    {e : V ≃L[ℂ] V} (he : ∀ x, e x = F (star c) x) (w : V) (f : V → ℂ) :
    h.appellHumbertData.normalizedTranslate (F β) (F (star c) w) (f ∘ F c ∘ e.symm) =
      h.appellHumbertData.normalizedTranslate (F β) (F c w) f ∘ F c ∘ e.symm := by
  have he_symm (x : V) : e.symm (F (star c) x) = x := by rw [← he, e.symm_apply_apply]
  have hB := h.apply_map_star_apply_map_star (Commute.all c (star c))
  ext z
  have hadd : F c (e.symm (z + F (star c) w)) = F c (e.symm z) + F c w := by
    rw [map_add, he_symm, map_add]
  have hBz : B (F (star c) w) z = B (F c w) (F c (e.symm z)) := by
    conv_lhs => rw [← e.apply_symm_apply z, he]; exact hB w (e.symm z)
  simp only [AppellHumbertData.normalizedTranslate_apply, Pi.smul_apply, smul_eq_mul,
    AppellHumbertData.twistedTranslate_apply, form_appellHumbertData, Function.comp_apply,
    hadd, hBz, hB w w, h.riemannForm_apply_map_star_apply_map_star c w]

/-- *Vanishing of off-diagonal double sums*: when {lean}`c` and {lean}`star c` are coprime, every
$`l \in L` is $`F(c) v` for some $`v`, {lean}`F (star c)` acts trivially on $`L^\perp / L`, and
$`z \ne 0` lies in $`\operatorname{star}(c)^{-1} L / L`, the sum over $`k \in c^{-1} L / L` of
$`N_{F(c)\, k.\mathrm{out}}(N_{F(c)\, z.\mathrm{out}}\, t)(x)` vanishes for every
{lean}`t ∈ h.appellHumbertData.thetaSpace` and $`x : V`. -/
theorem sum_normalizedTranslate_eq_zero (h : IsHermitianAction L F B β) {c : S}
    (hsurj : ∀ l ∈ L, ∃ v, F c v = l)
    (hstar_dual : ∀ a ∈ h.appellHumbertData.riemannForm.dualSubmodule L, F (star c) a - a ∈ L)
    (hc : IsCoprime c (star c)) {t : V → ℂ} (ht : t ∈ h.appellHumbertData.thetaSpace)
    [Fintype (ZLattice.comap ℂ L (F c : V →ₗ[ℂ] V) ⧸
      L.submoduleOf (ZLattice.comap ℂ L (F c : V →ₗ[ℂ] V)))]
    {z : ZLattice.comap ℂ L (F (star c) : V →ₗ[ℂ] V) ⧸
      L.submoduleOf (ZLattice.comap ℂ L (F (star c) : V →ₗ[ℂ] V))}
    (hz : z ≠ 0) (x : V) :
    ∑ k : ZLattice.comap ℂ L (F c : V →ₗ[ℂ] V) ⧸
        L.submoduleOf (ZLattice.comap ℂ L (F c : V →ₗ[ℂ] V)),
      h.appellHumbertData.normalizedTranslate (F β) (F c k.out)
        (h.appellHumbertData.normalizedTranslate (F β) (F c z.out) t) x = 0 := by
  by_contra hne
  have hkilled : F (star c) (F c z.out) ∈ L := by
    rw [F.map_apply_map_comm (star c) c]; exact h.map_mem c z.out.property
  have hdual := h.mem_dualSubmodule_of_sum_normalizedTranslate_ne_zero hsurj hkilled ht hne
  have hcz : F c z.out ∈ L := (L.sub_mem_iff_right hkilled).mp (hstar_dual _ hdual)
  obtain ⟨a, b, hab⟩ := hc
  have hz_mem : (z.out : V) ∈ L := by
    have hcomb : F (a * c + b * star c) z.out ∈ L := by
      simp only [map_add, map_mul, add_apply, mul_apply_eq_comp]
      exact add_mem (h.map_mem a hcz) (h.map_mem b z.out.property)
    simpa only [hab, map_one, one_apply_eq_self] using hcomb
  exact hz (by
    rw [← Submodule.Quotient.mk_out z]
    exact (Submodule.Quotient.mk_eq_zero _).mpr hz_mem)

end IsHermitianAction

end CommRing

end TauCeti
