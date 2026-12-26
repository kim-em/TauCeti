/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.BirkhoffSum.Basic
public import TauCeti.Algebra.Module.Filtration.Jump
import Mathlib.Algebra.GroupWithZero.Action.Units
import Mathlib.Algebra.GroupWithZero.Units.Lemmas
import Mathlib.LinearAlgebra.Prod
import Mathlib.Tactic.Ring
import TauCeti.GroupTheory.GroupAction.Hom
import scripts.DocRoles

set_option doc.verso true

/-!
# Vectors satisfying the Newton and Hodge equations

Let $`K` be a field with a ring endomorphism $`\sigma`, let $`\Phi : V \to V` be a
$`\sigma`-semilinear map of $`K`-vector spaces, let $`F` be a decreasing $`\mathbb{Z}`-indexed
filtration of $`V`, and let $`\pi \in K`. For a period $`s` and an integer $`k`, the set
$`\operatorname{newtonHodgeVectors}(\Phi, F, \pi, s, k)` consists of the nonzero vectors $`v`
satisfying

* the _Newton equation_ $`\Phi^s v = \pi^k \cdot v`, and
* the _Hodge equation_ $`\sum_{i < s} \deg_F(\Phi^i v) = k`, where $`\deg_F` is the filtration jump
  {name}`TauCeti.filtrationJump` of $`F`; the left side is the Birkhoff sum
  $`\operatorname{birkhoffSum}(\Phi, \operatorname{filtrationJump}(F))`.

In the motivating case of Gleason, Lim and Xu and of Chen, $`L` is the completion of the maximal
unramified extension of $`\mathbb{Q}_p`, $`G` is a connected reductive group over $`\mathbb{Q}_p`,
$`b \in G(L)` is decent of period $`s` (so $`b` and its Newton cocharacter $`\nu_b` are defined over
the unramified extension $`\mathbb{Q}_{p^s}`, and $`(b \sigma)^s = (s \nu_b)(p) \sigma^s`),
$`\rho : G \to \operatorname{GL}(V)` is a representation and $`\mu` a cocharacter of $`G` over a
finite extension $`K'` of $`L`. Then $`K` is $`\mathbb{Q}_{p^s}`, $`\sigma` its Frobenius, $`V`
stands for $`V \otimes \mathbb{Q}_{p^s}`, $`\Phi = \rho(b) \sigma` and $`\pi = p`. Since $`\sigma^s`
is the identity of $`\mathbb{Q}_{p^s}`, decency says that $`\Phi^s` is the Newton operator
$`\rho((s \nu_b)(p))` on $`V \otimes \mathbb{Q}_{p^s}`
({forward}`LinearMap.mem_newtonHodgeVectors_iff_of_iterate_eq`). The filtration is the trace
$`V \otimes \mathbb{Q}_{p^s} \cap \operatorname{Fil}^i_\mu(V \otimes K')` of the $`\mu`-filtration,
so that the jumps are those computed in $`V \otimes K'`
({forward}`LinearMap.mem_newtonHodgeVectors_comap_iff`). The sets $`V^{s,k}_{b,\mu}` obtained in
this way are the vectors through which Chen's criterion describes the crystalline monodromy group of
an admissible pair $`(b, \mu)`, as the common stabilizer of the lines they span.

The zero vector satisfies the Newton equation for every $`k` but has no jump, so it is excluded, and
the sets are therefore not subspaces. Their union over $`k` is not closed under addition either: for
$`b = \operatorname{diag}(p, 1)` in $`\operatorname{GL}_2`, $`s = 1` and the filtration with
$`\operatorname{Fil}^1 = K e_1`, the vectors $`e_1` and $`e_2` lie in $`V^{1,1}` and $`V^{1,0}`,
while $`e_1 + e_2` lies in no $`V^{1,k}` (see the examples at the end of the file).

## Main definitions

* $`\operatorname{newtonHodgeVectors}(\Phi, F, \pi, s, k)`: the nonzero $`v` with
  $`\Phi^s v = \pi^k \cdot v` and $`\sum_{i < s} \deg_F(\Phi^i v) = k`.

## Main results

* {forward}`LinearMap.mem_newtonHodgeVectors`: the membership criterion.
* {forward}`LinearMap.mem_newtonHodgeVectors_iff_of_iterate_eq`: the Newton equation through a
  Newton operator $`N` with $`\Phi^s = N`.
* {forward}`LinearMap.mem_newtonHodgeVectors_comap_iff`: for a filtration pulled back from a scalar
  extension, the Hodge equation in terms of the jumps there.
* {forward}`LinearMap.smul_mem_newtonHodgeVectors_iff`: multiplication by a nonzero scalar fixed by
  $`\sigma^s` preserves membership.
* {forward}`LinearMap.apply_mem_newtonHodgeVectors_iff`: an injective map intertwining two
  semilinear maps identifies the sets of the pulled-back filtration with those of the target.
* {forward}`LinearMap.birkhoffSum_filtrationJump_mul`,
  {forward}`LinearMap.mem_newtonHodgeVectors_mul`: the period $`s` may be replaced by a multiple
  $`s \cdot m`, with $`k` replaced by $`k \cdot m`.
* {forward}`LinearMap.mem_newtonHodgeVectors_iff_of_filtrationJump_eq`: for a filtration with a
  single jump $`h`, the Hodge equation reads $`s \cdot h = k`.

## References

* M. Chen, *Composantes connexes géométriques de la tour des espaces de modules de groupes
  p-divisibles*, Ann. Sci. Éc. Norm. Supér. 47 (2014), §3.3, Proposition 3.3.6.
* I. Gleason, D. G. Lim and Y. Xu, *The connected components of affine Deligne–Lusztig
  varieties*, arXiv:2208.07195v3, §5.1, equations (5.2)–(5.5).
-/

public section

open TauCeti

namespace LinearMap

variable {K V V' : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup V'] [Module K V']
  {σ : K →+* K}

/-- The vectors satisfying the *Newton and Hodge equations* for a {lean}`σ`-semilinear map
{lean}`Φ`, a filtration {lean}`F`, a scalar {lean}`π`, a period {lean}`s` and an integer {lean}`k`:
the nonzero $`v` with $`\Phi^s v = \pi^k \cdot v` and $`\sum_{i < s} \deg_F(\Phi^i v) = k`, where
$`\deg_F` is the filtration jump {lean}`TauCeti.filtrationJump F`. For $`\Phi = \rho(b) \sigma` with
$`b` decent of period {lean}`s`, $`\pi = p` and the trace of the $`\mu`-filtration, this is the set
$`V^{s,k}_{b,\mu}` of Gleason, Lim and Xu. -/
def newtonHodgeVectors (Φ : V →ₛₗ[σ] V) (F : ℤ → Submodule K V) (π : K) (s : ℕ) (k : ℤ) :
    Set V :=
  {v | v ≠ 0 ∧ Φ^[s] v = π ^ k • v ∧ birkhoffSum Φ (filtrationJump F) s v = k}

variable {Φ : V →ₛₗ[σ] V} {Φ' : V' →ₛₗ[σ] V'} {F : ℤ → Submodule K V}
  {F' : ℤ → Submodule K V'} {π c : K} {s : ℕ} {k : ℤ} {v : V}

/-- A vector satisfies the Newton and Hodge equations when it is nonzero,
$`\Phi^s v = \pi^k \cdot v`, and the degree sum $`\sum_{i < s} \deg_F(\Phi^i v)` is {lean}`k`. -/
@[simp]
theorem mem_newtonHodgeVectors :
    v ∈ Φ.newtonHodgeVectors F π s k ↔
      v ≠ 0 ∧ Φ^[s] v = π ^ k • v ∧ birkhoffSum Φ (filtrationJump F) s v = k :=
  Iff.rfl

/-- A vector satisfying the Newton and Hodge equations is nonzero. -/
theorem ne_zero_of_mem_newtonHodgeVectors (hv : v ∈ Φ.newtonHodgeVectors F π s k) : v ≠ 0 :=
  hv.1

/-- The zero vector does not satisfy the Newton and Hodge equations: it has no jump. -/
theorem zero_notMem_newtonHodgeVectors : (0 : V) ∉ Φ.newtonHodgeVectors F π s k :=
  fun h ↦ h.1 rfl

/-- If $`\Phi^s` agrees with a map {lean}`N`, such as the Newton operator $`\rho((s \nu_b)(p))` for
$`b` decent of period {lean}`s`, the Newton equation is the eigenvalue equation
{lean}`N v = π ^ k • v`. -/
theorem mem_newtonHodgeVectors_iff_of_iterate_eq {N : V → V} (hN : ∀ x, Φ^[s] x = N x) :
    v ∈ Φ.newtonHodgeVectors F π s k ↔
      v ≠ 0 ∧ N v = π ^ k • v ∧ birkhoffSum Φ (filtrationJump F) s v = k := by
  rw [mem_newtonHodgeVectors, hN]

/-- For the trace on {lean}`V` of a filtration {lean}`G` of a scalar extension $`\iota : V \to W`,
the Hodge equation asks that the jumps of the vectors $`\iota(\Phi^i v)` for {lean}`G`, for
$`i < s`, sum to {lean}`k`. -/
theorem mem_newtonHodgeVectors_comap_iff {L W : Type*} [Semiring L] [AddCommMonoid W]
    [Module L W] {τ : K →+* L} (ι : V →ₛₗ[τ] W) (G : ℤ → Submodule L W) :
    v ∈ Φ.newtonHodgeVectors (fun i ↦ (G i).comap ι) π s k ↔
      v ≠ 0 ∧ Φ^[s] v = π ^ k • v ∧
        ∑ i ∈ Finset.range s, filtrationJump G (ι (Φ^[i] v)) = k := by
  simp only [mem_newtonHodgeVectors, birkhoffSum, filtrationJump_comap]

/-- Multiplying a vector by a nonzero scalar does not change its degree sums: the $`i`-th iterate
is multiplied by the nonzero scalar $`\sigma^i c`. -/
theorem birkhoffSum_filtrationJump_smul (hc : c ≠ 0) (n : ℕ) (x : V) :
    birkhoffSum Φ (filtrationJump F) n (c • x) = birkhoffSum Φ (filtrationJump F) n x := by
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hσc : σ^[i] c ≠ 0 := by
    rw [← RingHom.coe_pow]
    exact (map_ne_zero _).2 hc
  rw [iterate_map_smulₛₗ, filtrationJump_smul hσc]

/-- Multiplication by a nonzero scalar fixed by $`\sigma^s`, such as an element of
$`\mathbb{Q}_{p^s}^x` with {lean}`σ` the Frobenius of $`\mathbb{Q}_{p^s}`, preserves the Newton and
Hodge equations. -/
theorem smul_mem_newtonHodgeVectors_iff (hc : c ≠ 0) (hσc : σ^[s] c = c) :
    c • v ∈ Φ.newtonHodgeVectors F π s k ↔ v ∈ Φ.newtonHodgeVectors F π s k := by
  have hu := IsUnit.mk0 c hc
  have hN : Φ^[s] (c • v) = π ^ k • c • v ↔ Φ^[s] v = π ^ k • v := by
    rw [iterate_map_smulₛₗ, hσc, smul_comm (π ^ k)]
    exact hu.smul_left_cancel
  simp only [mem_newtonHodgeVectors, ne_eq, hu.smul_eq_zero, hN, birkhoffSum_filtrationJump_smul hc]

/-- A linear map {lean}`f` intertwining {lean}`Φ` and {lean}`Φ'` carries a vector satisfying the
Newton and Hodge equations for the pulled-back filtration {lean}`fun i ↦ (F' i).comap f` to one
satisfying them for {lean}`F'`, provided its image is nonzero. -/
theorem apply_mem_newtonHodgeVectors {f : V →ₗ[K] V'} (hf : Function.Semiconj f Φ Φ')
    (hv : v ∈ Φ.newtonHodgeVectors (fun i ↦ (F' i).comap f) π s k) (hfv : f v ≠ 0) :
    f v ∈ Φ'.newtonHodgeVectors F' π s k := by
  obtain ⟨-, hN, hH⟩ := hv
  rw [filtrationJump_comap_eq_comp, hf.birkhoffSum_comp] at hH
  exact ⟨hfv, by rw [← hf.iterate_right s, hN, map_smul], hH⟩

/-- An injective linear map {lean}`f` intertwining {lean}`Φ` and {lean}`Φ'` identifies the vectors
satisfying the Newton and Hodge equations for the pulled-back filtration
{lean}`fun i ↦ (F' i).comap f` with those for {lean}`F'` in its image. For instance, for
{lean}`σ`-conjugation by an element $`g` of $`G(\mathbb{Q}_{p^s})`, $`\rho(g)` carries the sets of
$`(b, g^{-1} \mu g)` onto those of $`(g b \sigma(g)^{-1}, \mu)`. -/
theorem apply_mem_newtonHodgeVectors_iff {f : V →ₗ[K] V'} (hf : Function.Semiconj f Φ Φ')
    (hinj : Function.Injective f) :
    f v ∈ Φ'.newtonHodgeVectors F' π s k ↔
      v ∈ Φ.newtonHodgeVectors (fun i ↦ (F' i).comap f) π s k := by
  refine ⟨fun ⟨hfv, hN, hH⟩ ↦ ⟨fun hv ↦ hfv (by rw [hv, map_zero]), hinj ?_, ?_⟩,
    fun hv ↦ apply_mem_newtonHodgeVectors hf hv ((map_ne_zero_iff f hinj).2 hv.1)⟩
  · rw [map_smul, hf.iterate_right s, hN]
  · rwa [filtrationJump_comap_eq_comp, hf.birkhoffSum_comp]

/-- If $`\Phi^s` acts on {lean}`x` as a nonzero scalar, the degree sum of {lean}`x` over
$`s \cdot m` steps is {lean}`m` times its degree sum over {lean}`s` steps. -/
theorem birkhoffSum_filtrationJump_mul (hc : c ≠ 0) {x : V} (hx : Φ^[s] x = c • x) (m : ℕ) :
    birkhoffSum Φ (filtrationJump F) (s * m) x = m * birkhoffSum Φ (filtrationJump F) s x := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [mul_add_one, add_comm, birkhoffSum_add_right_apply, hx,
      birkhoffSum_filtrationJump_smul hc, ih]
    push_cast
    ring

/-- *Multiples of the period.* If {lean}`σ` fixes $`\pi \ne 0`, a vector satisfying the Newton and
Hodge equations for the period {lean}`s` and the integer {lean}`k` satisfies them for the period
$`s \cdot m` and the integer $`k \cdot m`. -/
theorem mem_newtonHodgeVectors_mul (hπ : π ≠ 0) (hσπ : σ π = π)
    (hv : v ∈ Φ.newtonHodgeVectors F π s k) (m : ℕ) :
    v ∈ Φ.newtonHodgeVectors F π (s * m) (k * m) := by
  obtain ⟨hv0, hN, hH⟩ := hv
  refine ⟨hv0, ?_, ?_⟩
  · rw [iterate_mul_apply_eq_pow_smul Φ (by rw [map_zpow₀, hσπ]) hN m, ← zpow_natCast,
      ← zpow_mul]
  · rw [birkhoffSum_filtrationJump_mul (zpow_ne_zero k hπ) hN, hH, mul_comm]

/-- If {lean}`Φ` is injective and every nonzero vector has jump {lean}`h` for {lean}`F`, as for a
filtration of a line, the Hodge equation reads $`s \cdot h = k`. For instance, for the rank-one
object $`\Phi = p^a \sigma` the Newton equation forces $`k = s \cdot a`, so for $`s > 0` the sets
$`V^{s,k}` are empty unless $`h = a`. -/
theorem mem_newtonHodgeVectors_iff_of_filtrationJump_eq (hΦ : Function.Injective Φ) {h : ℤ}
    (hF : ∀ x, x ≠ 0 → filtrationJump F x = h) :
    v ∈ Φ.newtonHodgeVectors F π s k ↔ v ≠ 0 ∧ Φ^[s] v = π ^ k • v ∧ s * h = k := by
  refine and_congr_right fun hv ↦ and_congr_right' ?_
  have hsum : birkhoffSum Φ (filtrationJump F) s v = s * h := by
    rw [birkhoffSum, Finset.sum_congr rfl fun i _ ↦ hF _ fun h0 ↦ hv <| hΦ.iterate i <| by
      rw [h0, iterate_map_zero]]
    simp
  rw [hsum]

end LinearMap

/-! ### Examples -/

open LinearMap

/-- For `b = 1`, so `Φ = σ`, and the standard character with jump `1`, every nonzero vector has
degree sum `s`, so `V^{s,0}` is empty for `s > 0`. (On `ℚ_{p^s}`, where `σ ^ s` is the identity,
every nonzero vector satisfies the Newton equation with `k = 0`, so this is the Hodge equation
failing.) -/
example {K : Type*} [Field K] (σ : K →+* K) {π : K} {s : ℕ} (hs : 0 < s) :
    σ.toSemilinearMap.newtonHodgeVectors (fun i ↦ if i ≤ 1 then ⊤ else ⊥) π s 0 = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun v hv ↦ ?_
  have hF (x : K) (hx : x ≠ 0) :
      filtrationJump (fun i : ℤ ↦ if i ≤ 1 then (⊤ : Submodule K K) else ⊥) x = 1 :=
    HasFiltrationJump.filtrationJump_eq
      (fun i j hij ↦ by split_ifs <;> first | omega | simp)
      ⟨by simp, by simpa using hx⟩
  have := ((mem_newtonHodgeVectors_iff_of_filtrationJump_eq
    (by simpa using (injective_iff_map_eq_zero σ).2 fun _ ↦ (map_eq_zero σ).1) hF).1 hv).2.2
  omega

/-- For `b = diag(p, 1)` in `GL₂`, `s = 1` and the filtration with `Fil¹ = K e₁`, the vectors `e₁`
and `e₂` lie in `V^{1,1}` and `V^{1,0}`, while `e₁ + e₂` lies in no `V^{1,k}`: the union of the
sets `V^{1,k}` over `k` is not closed under addition. -/
example {K : Type*} [Field K] {π : K} (hπ : π ≠ 1) :
    let Φ : K × K →ₗ[K] K × K := (π • LinearMap.id).prodMap LinearMap.id
    let F : ℤ → Submodule K (K × K) := fun i ↦
      if i ≤ 0 then ⊤ else if i ≤ 1 then K ∙ (1, 0) else ⊥
    ((1, 0) ∈ Φ.newtonHodgeVectors F π 1 1 ∧ (0, 1) ∈ Φ.newtonHodgeVectors F π 1 0) ∧
      ∀ k, (1, 1) ∉ Φ.newtonHodgeVectors F π 1 k := by
  intro Φ F
  have hF : Antitone F := fun i j hij ↦ by
    simp only [F]
    split_ifs <;> first | omega | simp
  have h₁ : HasFiltrationJump F ((1, 0) : K × K) 1 :=
    ⟨by simp [F, Submodule.mem_span_singleton_self], by simp [F]⟩
  have h₂ : HasFiltrationJump F ((0, 1) : K × K) 0 := by
    refine ⟨by simp [F], fun h ↦ ?_⟩
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 (by simpa [F] using h)
    simpa using congrArg Prod.snd ha
  refine ⟨⟨⟨by simp, by simp [Φ], by simp [h₁.filtrationJump_eq hF]⟩,
    ⟨by simp, by simp [Φ], by simp [h₂.filtrationJump_eq hF]⟩⟩, fun k hk ↦ hπ ?_⟩
  have h := congrArg Prod.fst hk.2.1
  have h' := congrArg Prod.snd hk.2.1
  simp only [Φ, Function.iterate_one, LinearMap.prodMap_apply, LinearMap.smul_apply,
    LinearMap.id_apply, smul_eq_mul, mul_one, Prod.smul_mk] at h h'
  rw [h, ← h']
