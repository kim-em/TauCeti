/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Convex.AffineOn
import scripts.DocRoles

set_option doc.verso true

/-!
# Quasi-arithmetic means

For a generator $`\varphi : \mathbb{R} \to \mathbb{R}`, a set $`I`, weights $`w` and data $`x` on a
finite type, the quasi-arithmetic mean is
$`M_{\varphi}(x; w) = \varphi^{-1}\left(\sum_i w(i) \varphi(x(i))\right)`, the inverse taken on $`I`
({forward_lean}`Function.invFunOn φ I`). It is the point $`m \in I` with
$`\varphi(m) = \sum_i w(i) \varphi(x(i))` whenever $`\varphi` is injective on $`I` and this average
lies in $`\varphi '' I`, as it does for
$`\varphi` continuous and injective (in particular strictly monotone) on an order-connected $`I`,
nonnegative weights of sum $`1` and data in $`I`; the generator $`\varphi = id` gives the weighted
arithmetic mean.

## Main definitions

* {forward_lean (ns := TauCeti)}`TauCeti.quasiArithMean φ I (w : Fin n → ℝ) x`: the quasi-arithmetic
  mean with generator $`\varphi` on $`I`.

## Main results

* {forward}`TauCeti.quasiArithMean_mem`, {forward}`TauCeti.apply_quasiArithMean`: for nonnegative
  weights of sum $`1` and data in $`I`, the mean lies in $`I` and $`\varphi` maps it to
  $`\sum_i w(i) \varphi(x(i))`; {forward}`TauCeti.quasiArithMean_eq_of_apply_eq` characterizes it by
  these two properties.
* {forward}`TauCeti.le_quasiArithMean_of_forall_le`,
  {forward}`TauCeti.quasiArithMean_le_of_forall_le`, {forward}`TauCeti.quasiArithMean_mem_Icc`: the
  mean is internal, between the smallest and the largest entry.
* {forward}`TauCeti.quasiArithMean_le_quasiArithMean`: if $`\psi \circ \varphi^{-1}` is convex on
  $`\varphi '' I`, then $`M_{\varphi} \le M_{\psi}` (Jensen's inequality).
* {forward}`TauCeti.quasiArithMean_le_quasiArithMean_iff`: *comparison*, $`M_{\varphi} \le M_{\psi}`
  for all finite weighted data in $`I` exactly when $`\psi \circ \varphi^{-1}` is convex on
  $`\varphi '' I`.
* {forward}`TauCeti.quasiArithMean_eq_iff`: *equivalence*, $`M_{\varphi} = M_{\psi}` for all finite
  weighted data in $`I` exactly when $`\psi = a \varphi + b` on $`I` with $`a > 0`.

## References

* G. H. Hardy, J. E. Littlewood and G. Pólya, _Inequalities_, 2nd ed., Cambridge University
  Press, 1952, Theorems 83 and 92, pp. 66 and 75.
* P. S. Bullen, _Handbook of Means and Their Inequalities_, Kluwer, 2003, Ch. IV, §1.2,
  Theorem 5, p. 271, and Theorem 5, p. 276.
-/

public section

open Finset Function Set

namespace TauCeti

variable {ι : Type*} [Fintype ι]

/-- The quasi-arithmetic mean {lean}`φ⁻¹ (∑ i, w i * φ (x i))` with generator {lean}`φ` on the set
{lean}`I`, the inverse taken on {lean}`I`. If {lean}`φ` is injective on {lean}`I` and
{lean}`∑ i, w i * φ (x i) ∈ φ '' I`, it is the unique $`m \in I` with
$`\varphi(m) = \sum_i w(i) \varphi(x(i))`; this holds for {lean}`φ` continuous and injective on an
order-connected {lean}`I`, nonnegative weights of sum $`1` and data in {lean}`I`. If the average is
not in $`\varphi '' I`, it is the junk value of {name}`Function.invFunOn`. -/
noncomputable def quasiArithMean (φ : ℝ → ℝ) (I : Set ℝ) (w x : ι → ℝ) : ℝ :=
  invFunOn φ I (∑ i, w i * φ (x i))

/-- The quasi-arithmetic mean is the inverse of {lean}`φ` on {lean}`I` at the weighted average of
the values of {lean}`φ`. -/
theorem quasiArithMean_def (φ : ℝ → ℝ) (I : Set ℝ) (w x : ι → ℝ) :
    quasiArithMean φ I w x = invFunOn φ I (∑ i, w i * φ (x i)) :=
  (rfl)

variable {φ ψ : ℝ → ℝ} {I : Set ℝ} {w x : ι → ℝ}

/-- *Characterization.* For {lean}`φ` injective on {lean}`I`, a point $`m \in I` with
{lean}`φ m = ∑ i, w i * φ (x i)` is the quasi-arithmetic mean. -/
theorem quasiArithMean_eq_of_apply_eq (hφi : InjOn φ I) {m : ℝ} (hm : m ∈ I)
    (h : φ m = ∑ i, w i * φ (x i)) : quasiArithMean φ I w x = m := by
  rw [quasiArithMean_def, ← h]
  exact hφi.leftInvOn_invFunOn hm

/-- The quasi-arithmetic mean of a constant family in {lean}`I` with weights of sum $`1` is the
constant. -/
theorem quasiArithMean_const (hφi : InjOn φ I) {c : ℝ} (hc : c ∈ I) (hw1 : ∑ i, w i = 1) :
    quasiArithMean φ I w (fun _ ↦ c) = c :=
  quasiArithMean_eq_of_apply_eq hφi hc (by rw [← sum_mul, hw1, one_mul])

/-- If the image $`\varphi '' I` is convex, then for nonnegative weights of sum $`1` and data in
{lean}`I` the weighted average of the values of {lean}`φ` is a value of {lean}`φ` on {lean}`I`, so
the mean lies in {lean}`I` and {lean}`φ` maps it to that average. -/
private theorem quasiArithMean_spec (hJ : Convex ℝ (φ '' I)) (hw : ∀ i, 0 ≤ w i)
    (hw1 : ∑ i, w i = 1) (hx : ∀ i, x i ∈ I) :
    quasiArithMean φ I w x ∈ I ∧ φ (quasiArithMean φ I w x) = ∑ i, w i * φ (x i) := by
  have hmem : ∑ i, w i * φ (x i) ∈ φ '' I := by
    simpa only [smul_eq_mul] using
      hJ.sum_mem (fun i _ ↦ hw i) hw1 fun i _ ↦ mem_image_of_mem φ (hx i)
  exact ⟨invFunOn_mem hmem, invFunOn_eq hmem⟩

/-- For a continuous generator on an order-connected set {lean}`I`, nonnegative weights of sum $`1`
and data in {lean}`I`, the quasi-arithmetic mean lies in {lean}`I`. -/
theorem quasiArithMean_mem (hI : I.OrdConnected) (hφc : ContinuousOn φ I) (hw : ∀ i, 0 ≤ w i)
    (hw1 : ∑ i, w i = 1) (hx : ∀ i, x i ∈ I) : quasiArithMean φ I w x ∈ I :=
  (quasiArithMean_spec (hI.isPreconnected.image φ hφc).ordConnected.convex hw hw1 hx).1

/-- For a continuous generator on an order-connected set {lean}`I`, nonnegative weights of sum $`1`
and data in {lean}`I`, {lean}`φ` maps the quasi-arithmetic mean to {lean}`∑ i, w i * φ (x i)`. -/
theorem apply_quasiArithMean (hI : I.OrdConnected) (hφc : ContinuousOn φ I)
    (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) (hx : ∀ i, x i ∈ I) :
    φ (quasiArithMean φ I w x) = ∑ i, w i * φ (x i) :=
  (quasiArithMean_spec (hI.isPreconnected.image φ hφc).ordConnected.convex hw hw1 hx).2

/-- A lower bound of the data is a lower bound of the quasi-arithmetic mean, for a continuous
strictly increasing generator on an order-connected set {lean}`I`, nonnegative weights of sum $`1`
and data in {lean}`I`. -/
theorem le_quasiArithMean_of_forall_le (hI : I.OrdConnected) (hφc : ContinuousOn φ I)
    (hφm : StrictMonoOn φ I) (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) (hx : ∀ i, x i ∈ I)
    {c : ℝ} (h : ∀ i, c ≤ x i) : c ≤ quasiArithMean φ I w x := by
  have : Nonempty ι := (exists_ne_zero_of_sum_ne_zero (hw1.trans_ne one_ne_zero)).nonempty
  obtain ⟨i, -, hi⟩ := exists_mem_eq_inf' univ_nonempty x
  refine (h i).trans ?_
  rw [← hφm.le_iff_le (hx i) (quasiArithMean_mem hI hφc hw hw1 hx),
    apply_quasiArithMean hI hφc hw hw1 hx]
  calc φ (x i) = ∑ j, w j * φ (x i) := by rw [← sum_mul, hw1, one_mul]
    _ ≤ ∑ j, w j * φ (x j) := sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
      (hφm.monotoneOn (hx i) (hx j) (hi ▸ inf'_le _ (mem_univ j))) (hw j)

/-- An upper bound of the data is an upper bound of the quasi-arithmetic mean, for a continuous
strictly increasing generator on an order-connected set {lean}`I`, nonnegative weights of sum $`1`
and data in {lean}`I`. -/
theorem quasiArithMean_le_of_forall_le (hI : I.OrdConnected) (hφc : ContinuousOn φ I)
    (hφm : StrictMonoOn φ I) (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) (hx : ∀ i, x i ∈ I)
    {c : ℝ} (h : ∀ i, x i ≤ c) : quasiArithMean φ I w x ≤ c := by
  have : Nonempty ι := (exists_ne_zero_of_sum_ne_zero (hw1.trans_ne one_ne_zero)).nonempty
  obtain ⟨i, -, hi⟩ := exists_mem_eq_sup' univ_nonempty x
  refine le_trans ?_ (h i)
  rw [← hφm.le_iff_le (quasiArithMean_mem hI hφc hw hw1 hx) (hx i),
    apply_quasiArithMean hI hφc hw hw1 hx]
  calc ∑ j, w j * φ (x j)
      ≤ ∑ j, w j * φ (x i) := sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
        (hφm.monotoneOn (hx j) (hx i) (hi ▸ le_sup' _ (mem_univ j))) (hw j)
    _ = φ (x i) := by rw [← sum_mul, hw1, one_mul]

/-- *Well defined and internal.* For a continuous strictly increasing generator on an
order-connected set {lean}`I`, nonnegative weights of sum $`1` and data in {lean}`I`, the
quasi-arithmetic mean lies in {lean}`I`, {lean}`φ` maps it to {lean}`∑ i, w i * φ (x i)`, and it
lies between the smallest and the largest entry. -/
theorem quasiArithMean_mem_Icc [Nonempty ι] (hI : I.OrdConnected) (hφc : ContinuousOn φ I)
    (hφm : StrictMonoOn φ I) (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) (hx : ∀ i, x i ∈ I) :
    quasiArithMean φ I w x ∈ I ∧ φ (quasiArithMean φ I w x) = ∑ i, w i * φ (x i) ∧
      quasiArithMean φ I w x ∈
        Icc (univ.inf' univ_nonempty x) (univ.sup' univ_nonempty x) :=
  ⟨quasiArithMean_mem hI hφc hw hw1 hx, apply_quasiArithMean hI hφc hw hw1 hx,
    le_quasiArithMean_of_forall_le hI hφc hφm hw hw1 hx fun k ↦ inf'_le _ (mem_univ k),
    quasiArithMean_le_of_forall_le hI hφc hφm hw hw1 hx fun k ↦ le_sup' _ (mem_univ k)⟩

/-- *Jensen's inequality for quasi-arithmetic means.* If $`\psi \circ \varphi^{-1}` is convex on
$`\varphi '' I`, for {lean}`φ` injective on {lean}`I` and {lean}`ψ` continuous and strictly
increasing on an order-connected set {lean}`I`, then $`M_{\varphi} \le M_{\psi}` for nonnegative
weights of sum $`1` and data in {lean}`I`. -/
theorem quasiArithMean_le_quasiArithMean (hI : I.OrdConnected) (hφi : InjOn φ I)
    (hψc : ContinuousOn ψ I) (hψm : StrictMonoOn ψ I)
    (hconv : ConvexOn ℝ (φ '' I) (ψ ∘ invFunOn φ I)) (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (hx : ∀ i, x i ∈ I) : quasiArithMean φ I w x ≤ quasiArithMean ψ I w x := by
  rw [← hψm.le_iff_le (quasiArithMean_spec hconv.1 hw hw1 hx).1
    (quasiArithMean_mem hI hψc hw hw1 hx), apply_quasiArithMean hI hψc hw hw1 hx]
  have h := hconv.map_sum_le (t := univ) (fun i _ ↦ hw i) hw1
    fun i _ ↦ mem_image_of_mem φ (hx i)
  simp only [smul_eq_mul, comp_apply, hφi.leftInvOn_invFunOn (hx _)] at h
  rwa [quasiArithMean_def]

/-- Two weights $`a, b \ge 0` of sum $`1` and two points $`y, z \in I` satisfy the hypotheses on
weights and data of the results above. -/
private theorem pair_weights_data {a b y z : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hy : y ∈ I) (hz : z ∈ I) :
    (∀ i, 0 ≤ (![a, b] : Fin 2 → ℝ) i) ∧ ∑ i, (![a, b] : Fin 2 → ℝ) i = 1 ∧
      ∀ i, (![y, z] : Fin 2 → ℝ) i ∈ I :=
  ⟨by simp [Fin.forall_fin_two, ha, hb], by simpa using hab, by simp [Fin.forall_fin_two, hy, hz]⟩

/-- For two points $`y, z \in I` with weights $`a, b \ge 0` of sum $`1`, {lean}`ψ` maps $`M_{\psi}`
to the weighted average of the values of $`\psi \circ \varphi^{-1}` at {lean}`φ y` and {lean}`φ z`.
-/
private theorem apply_quasiArithMean_pair (hI : I.OrdConnected) (hφi : InjOn φ I)
    (hψc : ContinuousOn ψ I) {y z a b : ℝ} (hy : y ∈ I) (hz : z ∈ I) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) :
    ψ (quasiArithMean ψ I ![a, b] ![y, z]) =
      a • (ψ ∘ invFunOn φ I) (φ y) + b • (ψ ∘ invFunOn φ I) (φ z) := by
  obtain ⟨hw, hw1, hx⟩ := pair_weights_data ha hb hab hy hz
  rw [apply_quasiArithMean hI hψc hw hw1 hx]
  simp [Fin.sum_univ_two, hφi.leftInvOn_invFunOn hy, hφi.leftInvOn_invFunOn hz]

/-- For two points $`y, z \in I` with weights $`a, b`, {lean}`ψ` maps $`M_{\varphi}` to the value of
$`\psi \circ \varphi^{-1}` at the weighted average of {lean}`φ y` and {lean}`φ z`. -/
private theorem apply_quasiArithMean_pair_left (a b y z : ℝ) :
    ψ (quasiArithMean φ I ![a, b] ![y, z]) = (ψ ∘ invFunOn φ I) (a • φ y + b • φ z) := by
  simp [quasiArithMean_def, Fin.sum_univ_two]

/-- *Comparison of quasi-arithmetic means.* For continuous generators on an order-connected set
{lean}`I`, with {lean}`φ` injective and {lean}`ψ` strictly increasing there,
$`M_{\varphi} \le M_{\psi}` for all finite weighted data in {lean}`I` exactly when
$`\psi \circ \varphi^{-1}` is convex on $`\varphi '' I`. -/
theorem quasiArithMean_le_quasiArithMean_iff (hI : I.OrdConnected) (hφc : ContinuousOn φ I)
    (hφi : InjOn φ I) (hψc : ContinuousOn ψ I) (hψm : StrictMonoOn ψ I) :
    (∀ (n : ℕ) (w x : Fin n → ℝ), (∀ i, 0 ≤ w i) → ∑ i, w i = 1 → (∀ i, x i ∈ I) →
        quasiArithMean φ I w x ≤ quasiArithMean ψ I w x) ↔
      ConvexOn ℝ (φ '' I) (ψ ∘ invFunOn φ I) := by
  refine ⟨fun h ↦ ⟨(hI.isPreconnected.image φ hφc).ordConnected.convex, ?_⟩,
    fun hconv n w x hw hw1 hx ↦ quasiArithMean_le_quasiArithMean hI hφi hψc hψm hconv hw hw1 hx⟩
  rintro _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩ a b ha hb hab
  obtain ⟨hw, hw1, hx⟩ := pair_weights_data ha hb hab hy hz
  rw [← apply_quasiArithMean_pair_left, ← apply_quasiArithMean_pair hI hφi hψc hy hz ha hb hab]
  exact hψm.monotoneOn (quasiArithMean_mem hI hφc hw hw1 hx)
    (quasiArithMean_mem hI hψc hw hw1 hx) (h 2 _ _ hw hw1 hx)

/-- *Equivalent generators.* For continuous strictly increasing generators $`\varphi, \psi` on an
order-connected set {lean}`I`, $`M_{\varphi} = M_{\psi}` for all finite weighted data in {lean}`I`
exactly when $`\psi = a \varphi + b` on {lean}`I` for some $`a > 0` and $`b`. -/
theorem quasiArithMean_eq_iff (hI : I.OrdConnected) (hφc : ContinuousOn φ I)
    (hφm : StrictMonoOn φ I) (hψc : ContinuousOn ψ I) (hψm : StrictMonoOn ψ I) :
    (∀ (n : ℕ) (w x : Fin n → ℝ), (∀ i, 0 ≤ w i) → ∑ i, w i = 1 → (∀ i, x i ∈ I) →
        quasiArithMean φ I w x = quasiArithMean ψ I w x) ↔
      ∃ a b : ℝ, 0 < a ∧ ∀ y ∈ I, ψ y = a * φ y + b := by
  constructor
  · intro h
    rcases I.subsingleton_or_nontrivial with hs | ⟨p, hp, q, hq, hpq⟩
    · rcases I.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
      · exact ⟨1, 0, one_pos, by simp⟩
      · exact ⟨1, ψ p - φ p, one_pos, fun y hy ↦ by rw [hs hy hp]; ring⟩
    wlog hlt : p < q generalizing p q
    · exact this q hq p hp hpq.symm (hpq.lt_or_gt.resolve_left hlt)
    have hconv := (quasiArithMean_le_quasiArithMean_iff hI hφc hφm.injOn hψc hψm).1
      fun n w x hw hw1 hx ↦ (h n w x hw hw1 hx).le
    -- The reverse comparison gives concavity of `ψ ∘ φ⁻¹`.
    have hconc : ConcaveOn ℝ (φ '' I) (ψ ∘ invFunOn φ I) := by
      refine ⟨hconv.1, ?_⟩
      rintro _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩ a b ha hb hab
      obtain ⟨hw, hw1, hx⟩ := pair_weights_data ha hb hab hy hz
      rw [← apply_quasiArithMean_pair_left,
        ← apply_quasiArithMean_pair hI hφm.injOn hψc hy hz ha hb hab, h 2 _ _ hw hw1 hx]
    obtain ⟨a, b, hab⟩ := hconv.exists_forall_eq_mul_add_of_concaveOn hconc
    have hψ (y : ℝ) (hy : y ∈ I) : ψ y = a * φ y + b := by
      simpa [hφm.injOn.leftInvOn_invFunOn hy] using hab (φ y) (mem_image_of_mem φ hy)
    refine ⟨a, b, ?_, hψ⟩
    have h1 := hψm hp hq hlt
    have h2 := hφm hp hq hlt
    rw [hψ p hp, hψ q hq] at h1
    nlinarith
  · rintro ⟨a, b, -, hψ⟩ n w x hw hw1 hx
    refine (quasiArithMean_eq_of_apply_eq hψm.injOn (quasiArithMean_mem hI hφc hw hw1 hx) ?_).symm
    rw [hψ _ (quasiArithMean_mem hI hφc hw hw1 hx), apply_quasiArithMean hI hφc hw hw1 hx,
      mul_sum]
    simp only [hψ _ (hx _), mul_add, sum_add_distrib, ← sum_mul, hw1, one_mul]
    congr 1
    exact sum_congr rfl fun i _ ↦ by ring

end TauCeti
