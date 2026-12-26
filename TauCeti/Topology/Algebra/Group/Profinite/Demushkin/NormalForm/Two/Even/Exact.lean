/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Group.Profinite.Demushkin.CupSquare
public import TauCeti.Topology.Algebra.Group.Profinite.Demushkin.NormalForm.NeTwo
public import TauCeti.Topology.Algebra.Group.Profinite.Demushkin.NormalForm.Two.Even.Approximation
public import TauCeti.Topology.Algebra.Group.Profinite.Free.Automorphism
import scripts.DocRoles

set_option doc.verso true

/-!
# Labute's normal form for the dyadic Demushkin groups of even rank

Let {forward_lean (ns := TauCeti.IsDemushkin)}`F = freeProP 2 (Fin n)` be the free pro-$`2` group on
an even number $`n` of generators and let $`r` be a relator presenting a Demushkin group
$`G = \langle x_1, \ldots, x_n \mid r\rangle` with $`q(G) = 2`; such a relator automatically lies in
$`\Phi(F)`. Labute's Theorem 3 says that a continuous automorphism of $`F` carries $`r` to one of
the words

  $`x_1^{2+\alpha} (x_1, x_2) x_3^{2^f} (x_3, x_4) \cdots (x_{n-1}, x_n)`, $`2 \le f < \infty`, or
  $`x_1^{2+\alpha} (x_1, x_2) (x_3, x_4) \cdots (x_{n-1}, x_n)`, the value $`f = \infty`,

with a $`2`-adic exponent $`\alpha \in 4\mathbb{Z}_2`, so that $`G` is presented by that word. This
file proves it, by Labute's route (pp. 118–119). Since $`q(G) = 2`, the cup form of $`G` is not
alternating, and the normal form modulo $`\lambda_2(F)` carries the class of $`r` to that of
$`x_1^2 (x_1, x_2) \cdots (x_{n-1}, x_n)`
({name}`TauCeti.IsDemushkin.exists_continuousMulEquiv_gradedMap_eq_gradedMk_demushkinWordTwoEven`);
the successive approximation with tails then carries $`r` itself to the intermediate form
$`x_1^{2+\alpha} (x_1, x_2) \cdot ((x_3, x_4) \cdots (x_{n-1}, x_n) x_3^{\alpha_3} \cdots x_n^{\alpha_n})`
with $`2`-adic exponents divisible by $`4`
({name}`TauCeti.freeProP.exists_continuousMulEquiv_apply_eq_padicPow_mul_labuteComm_mul`). At rank
$`n = 2` there is no tail relator and the theorem is proved. For $`n \ge 4`, the tail relator
$`r' = (x_3, x_4) \cdots (x_{n-1}, x_n) x_3^{\alpha_3} \cdots x_n^{\alpha_n}` is a word in
$`x_3, \ldots, x_n` alone. Read in the free pro-$`2` group on those $`n - 2 \ge 2` generators, $`r'`
has the class of $`(x_3, x_4) \cdots (x_{n-1}, x_n)` in $`gr_1`, so it presents a Demushkin group
whose $`q`-invariant is not $`2`, and the normal-form theorem for $`q \ne 2`
({name}`TauCeti.freeProP.exists_continuousMulEquiv_apply_demushkinWordNeTwo_zero_mul_eq`) carries
$`r'` to $`x_3^{q'} (x_3, x_4) \cdots (x_{n-1}, x_n)` with $`q' = 0` or $`q' = 2^f`, $`f \ge 2`.
Extending that automorphism to $`F` by fixing $`x_1` and $`x_2`
({name}`TauCeti.freeProP.finSuccExtend`, twice) gives the theorem.

The exponent $`\alpha` is a genuine $`2`-adic integer, so the normal form is written with the
$`2`-adic power $`x_1^{2 + \alpha}` of {name}`TauCeti.IsProP.padicPow` rather than as the word
{name}`TauCeti.demushkinWordTwoEven`, whose exponent is a natural number. The parameters $`\alpha`
and $`f` are not identified here: by the corollary to Labute's Theorem 4, the image of the canonical
character of $`G` is $`\{\pm 1\} \times U^{(f)}` when $`2^f \mid \alpha` and the twisted subgroup
$`U^{[v_2(\alpha)]}` otherwise, which is how the classification pins them, and this file proves only
the existence of the normal form.

## Main results

* {forward_lean (ns := TauCeti.IsDemushkin)}`exists_continuousMulEquiv_apply_eq_padicPow_mul_labuteComm_mul_demushkinWordNeTwo`,
  in the namespace {name}`TauCeti.freeProP`: a relator of $`F` with the class of
  $`x_1^2 (x_1, x_2) \cdots (x_{n-1}, x_n)` in $`gr_1(F)`, $`n` even, is carried by a continuous
  automorphism of $`F` to $`x_1^{2+\alpha} (x_1, x_2) x_3^{q'} (x_3, x_4) \cdots (x_{n-1}, x_n)`
  with $`4 \mid \alpha` in $`\mathbb{Z}_2` and $`q' = 0` or $`q' = 2^f` for some $`f \ge 2`.
* {forward_lean (ns := TauCeti.IsDemushkin)}`exists_continuousMulEquiv_apply_eq_padicPow_mul_labuteComm_mul_demushkinWordNeTwo`,
  in the namespace {name}`TauCeti.IsDemushkin`: *Labute's Theorem 3 for $`q = 2` and even rank*, the
  previous statement for a relator presenting a Demushkin group with $`q = 2` on an even number of
  generators (such a relator automatically lies in $`\Phi(F)`).
* {forward (full := TauCeti.IsDemushkin.exists_continuousMulEquiv_presentedProP_padicPow_mul_labuteComm_mul_demushkinWordNeTwo)}`exists_continuousMulEquiv_presentedProP_padicPow_mul_labuteComm_mul_demushkinWordNeTwo`,
  in the namespace {name}`TauCeti.IsDemushkin`: a Demushkin group at $`p = 2` of even rank $`n` with
  $`q = 2` is topologically isomorphic to
  $`\langle x_1, \ldots, x_n \mid x_1^{2+\alpha} (x_1, x_2) x_3^{q'} (x_3, x_4) \cdots (x_{n-1}, x_n)\rangle`
  for such $`\alpha` and $`q'`.

## References

* J. Labute, _Classification of Demushkin groups_, Canad. J. Math. 19 (1967), 106–132, §3,
  Theorem 3, case (3).
* J.-P. Serre, _Galois Cohomology_, Chapter I, §4.5.
-/

public section

namespace TauCeti

universe u

namespace freeProP

variable {k : ℕ}

/-- {lean}`freeProP.map Fin.succ` carries a $`2`-adic power of a generator of the free pro-$`2`
group on {lean}`k` generators to the same $`2`-adic power of the shifted generator. -/
private theorem map_succ_padicPow (j : Fin k) (c : ℤ_[2]) :
    map (Fin.succ : Fin k → Fin (k + 1)) ((isProP_freeProP 2 (Fin k)).padicPow (of j) c) =
      (isProP_freeProP 2 (Fin (k + 1))).padicPow (of j.succ) c := by
  have h := (isProP_freeProP 2 (Fin k)).map_padicPow (isProP_freeProP 2 (Fin (k + 1)))
    (map (p := 2) (Fin.succ : Fin k → Fin (k + 1)) : freeProP 2 (Fin k) →* freeProP 2 (Fin (k + 1)))
    (by exact (map Fin.succ).continuous) (of j) c
  rwa [MonoidHom.coe_ofClass, map_of] at h

/-- The generators $`x_3, \ldots, x_{k+2}` of the free pro-$`2` group on $`k + 2` generators are the
images of the generators $`x_1, \ldots, x_k` of the free pro-$`2` group on {lean}`k` generators
under {lean}`freeProP.map Fin.succ`, applied twice. -/
private theorem map_succ_map_succ_freeProPGen (i : ℕ) :
    map (Fin.succ : Fin (k + 1) → Fin (k + 2)) (map (Fin.succ : Fin k → Fin (k + 1))
      (freeProPGen 2 k i)) = freeProPGen 2 (k + 2) (i + 2) := by
  rw [map_succ_freeProPGen, map_succ_freeProPGen]

/-- *The tail relator, read on $`x_1, \ldots, x_{n-2}`.* For a family of $`2`-adic exponents
{lean}`a` on the generators of the free pro-$`2` group on $`k + 2` generators, the tail relator
$`(x_3, x_4) \cdots (x_{k+1}, x_{k+2}) x_3^{a_3} \cdots x_{k+2}^{a_{k+2}}` is the image under
{lean}`freeProP.map Fin.succ`, applied twice, of the relator
$`(x_1, x_2) \cdots (x_{k-1}, x_k) x_1^{a_3} \cdots x_k^{a_{k+2}}` of the free pro-$`2` group on
{lean}`k` generators. -/
private theorem demushkinWordNeTwo_mul_prod_tail_eq (a : Fin (k + 2) → ℤ_[2]) :
    demushkinWordNeTwo 0 k (fun i ↦ freeProPGen 2 (k + 2) (i + 2)) *
        (((List.finRange (k + 2)).drop 2).map fun i ↦
          (isProP_freeProP 2 (Fin (k + 2))).padicPow (of i) (a i)).prod =
      map (Fin.succ : Fin (k + 1) → Fin (k + 2)) (map (Fin.succ : Fin k → Fin (k + 1))
        (demushkinWordNeTwo 0 k (freeProPGen 2 k) *
          ((List.finRange k).map fun j ↦
            (isProP_freeProP 2 (Fin k)).padicPow (of j) (a j.succ.succ)).prod)) := by
  simp only [map_mul, map_demushkinWordNeTwo, map_list_prod, List.map_map, Function.comp_def,
    map_succ_map_succ_freeProPGen, map_succ_padicPow, List.finRange_succ, List.map_cons,
    List.drop_succ_cons, List.drop_zero]

/-- *Extending the tail normalisation to the first two generators.* Let {lean}`e'` be an
automorphism of the free pro-$`2` group on {lean}`k` generators carrying the tail relator
$`w_0 \cdot T` to $`w_q`. Then an automorphism $`E` of the free pro-$`2` group on $`k + 2`
generators fixes the head $`x_1^{2+\alpha} (x_1, x_2)` and carries the embedded tail relator to
$`x_3^q (x_3, x_4) \cdots (x_{n-1}, x_n)`, so it carries their product to the product of the head
with that word. -/
private theorem exists_continuousMulEquiv_apply_head_mul_map_succ_succ (α : ℤ_[2])
    (T : freeProP 2 (Fin k)) (q : ℕ) (e' : freeProP 2 (Fin k) ≃ₜ* freeProP 2 (Fin k))
    (he' : e' (demushkinWordNeTwo 0 k (freeProPGen 2 k) * T) =
      demushkinWordNeTwo q k (freeProPGen 2 k)) :
    ∃ E : freeProP 2 (Fin (k + 2)) ≃ₜ* freeProP 2 (Fin (k + 2)),
      E ((isProP_freeProP 2 (Fin (k + 2))).padicPow (freeProPGen 2 (k + 2) 0) (2 + α) *
        labuteComm (freeProPGen 2 (k + 2) 0) (freeProPGen 2 (k + 2) 1) *
        map (Fin.succ : Fin (k + 1) → Fin (k + 2)) (map (Fin.succ : Fin k → Fin (k + 1))
          (demushkinWordNeTwo 0 k (freeProPGen 2 k) * T))) =
      (isProP_freeProP 2 (Fin (k + 2))).padicPow (freeProPGen 2 (k + 2) 0) (2 + α) *
        labuteComm (freeProPGen 2 (k + 2) 0) (freeProPGen 2 (k + 2) 1) *
        demushkinWordNeTwo q k fun i ↦ freeProPGen 2 (k + 2) (i + 2) := by
  set E : freeProP 2 (Fin (k + 2)) ≃ₜ* freeProP 2 (Fin (k + 2)) :=
    finSuccExtend (finSuccExtend e') with hE_def
  have hE0 : E (freeProPGen 2 (k + 2) 0) = freeProPGen 2 (k + 2) 0 :=
    finSuccExtend_freeProPGen_zero _
  have hE1 : E (freeProPGen 2 (k + 2) 1) = freeProPGen 2 (k + 2) 1 := by
    have h1 : freeProPGen 2 (k + 2) 1 = map Fin.succ (freeProPGen 2 (k + 1) 0) :=
      (map_succ_freeProPGen 0).symm
    rw [h1, hE_def, finSuccExtend_map_succ, finSuccExtend_freeProPGen_zero]
  have hEhead : E ((isProP_freeProP 2 (Fin (k + 2))).padicPow (freeProPGen 2 (k + 2) 0) (2 + α) *
        labuteComm (freeProPGen 2 (k + 2) 0) (freeProPGen 2 (k + 2) 1)) =
      (isProP_freeProP 2 (Fin (k + 2))).padicPow (freeProPGen 2 (k + 2) 0) (2 + α) *
        labuteComm (freeProPGen 2 (k + 2) 0) (freeProPGen 2 (k + 2) 1) := by
    have hmap := (isProP_freeProP 2 (Fin (k + 2))).map_padicPow (isProP_freeProP 2 (Fin (k + 2)))
      (E : freeProP 2 (Fin (k + 2)) →* freeProP 2 (Fin (k + 2))) E.continuous
      (freeProPGen 2 (k + 2) 0) (2 + α)
    rw [MonoidHom.coe_ofClass] at hmap
    simp only [map_mul, map_labuteComm, hmap, hE0, hE1]
  have hEtail : E (map (Fin.succ : Fin (k + 1) → Fin (k + 2))
        (map (Fin.succ : Fin k → Fin (k + 1)) (demushkinWordNeTwo 0 k (freeProPGen 2 k) * T))) =
      demushkinWordNeTwo q k fun i ↦ freeProPGen 2 (k + 2) (i + 2) := by
    rw [hE_def, finSuccExtend_map_succ, finSuccExtend_map_succ, he']
    simp only [map_demushkinWordNeTwo, Function.comp_def, map_succ_map_succ_freeProPGen]
  exact ⟨E, by rw [map_mul, hEhead, hEtail]⟩

/-- *The exact form of the dyadic relators of even rank.* Let {lean}`n` be even and let
$`r \in \lambda_1(F)` be a relator of the free pro-$`2` group $`F` on {lean}`n` generators with the
class of $`x_1^2 (x_1, x_2) (x_3, x_4) \cdots (x_{n-1}, x_n)` in $`gr_1(F)`. Then a continuous
automorphism of $`F` carries {lean}`r` to
$`x_1^{2+\alpha} (x_1, x_2) x_3^q (x_3, x_4) \cdots (x_{n-1}, x_n)`, where
$`\alpha \in \mathbb{Z}_2` is divisible by $`4` and $`q = 0`, Labute's level $`f = \infty`, or
$`q = 2^f` for some $`f \ge 2`. The last factor is the $`q \ne 2` word
$`x_3^q (x_3, x_4) \cdots (x_{n-1}, x_n)` on $`n - 2` letters, read on the generators shifted by
two. The theorem assumes only the degree-one class of {lean}`r`, not that {lean}`r` is the relator
of a Demushkin group. -/
theorem exists_continuousMulEquiv_apply_eq_padicPow_mul_labuteComm_mul_demushkinWordNeTwo {n : ℕ}
    (hn : Even n) (r : pLowerCentralSeries 2 (freeProP 2 (Fin n)) 1)
    (h : gradedMk 2 (freeProP 2 (Fin n)) 1 r = gradedMk 2 (freeProP 2 (Fin n)) 1
      ⟨demushkinWordNeTwo 2 n (freeProPGen 2 n),
        demushkinWordNeTwo_mem_pLowerCentralSeries_one dvd_rfl n _⟩) :
    ∃ (e : freeProP 2 (Fin n) ≃ₜ* freeProP 2 (Fin n)) (α : ℤ_[2]) (q : ℕ),
      (4 : ℤ_[2]) ∣ α ∧ (q = 0 ∨ ∃ f, 2 ≤ f ∧ q = 2 ^ f) ∧
        e r = (isProP_freeProP 2 (Fin n)).padicPow (freeProPGen 2 n 0) (2 + α) *
          labuteComm (freeProPGen 2 n 0) (freeProPGen 2 n 1) *
          demushkinWordNeTwo q (n - 2) fun i ↦ freeProPGen 2 n (i + 2) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn0
  · -- Rank zero: the free pro-`2` group on no generators is trivial.
    exact ⟨ContinuousMulEquiv.refl _, 0, 0, dvd_zero _, Or.inl rfl, Subsingleton.elim _ _⟩
  have hn2 : 2 ≤ n := by
    obtain ⟨m, hm⟩ := hn
    omega
  -- The intermediate form: `e₁ r = x₁^{2+α} (x₁, x₂) · ((x₃, x₄) ⋯ (x_{n-1}, x_n) t₃ ⋯ t_n)`, with
  -- each tail `t_i = x_i^{a_i}` a `2`-adic power of `x_i` whose exponent is divisible by `4`.
  obtain ⟨e₁, α, a, hα, ha, he₁⟩ :=
    exists_continuousMulEquiv_apply_eq_padicPow_mul_labuteComm_mul hn hn0 r h
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  have hk : Even k := by
    obtain ⟨m, hm⟩ := hn
    exact ⟨m - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at he₁ ⊢
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · -- Rank two: there is no tail relator, and the relator is already `x₁^{2+α} (x₁, x₂)`.
    refine ⟨e₁, α, 0, hα, Or.inl rfl, ?_⟩
    rw [he₁]
    simp [demushkinWordNeTwo_def, List.finRange_succ]
  -- The tail relator, read on `x₃, …, x_n`, is normalised by the case `q ≠ 2`.
  set T : freeProP 2 (Fin k) := ((List.finRange k).map fun j ↦
    (isProP_freeProP 2 (Fin k)).padicPow (of j) (a j.succ.succ)).prod
  have h4 : ((2 : ℕ) : ℤ_[2]) ^ 2 = 4 := by norm_num
  have hT : T ∈ pLowerCentralSeries 2 (freeProP 2 (Fin k)) 2 :=
    (pLowerCentralSeries 2 (freeProP 2 (Fin k)) 2).list_prod_mem fun x hx ↦ by
      obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx
      exact (padicPow_mem_pLowerCentralSeries_iff j _ 2).2 (h4 ▸ ha _)
  obtain ⟨e', q, hq', he'⟩ :=
    exists_continuousMulEquiv_apply_demushkinWordNeTwo_zero_mul_eq hk hkpos.ne' hT
  obtain ⟨E, hE⟩ := exists_continuousMulEquiv_apply_head_mul_map_succ_succ α T q e' he'
  refine ⟨e₁.trans E, α, q, hα, hq', ?_⟩
  rw [ContinuousMulEquiv.trans_apply, he₁, demushkinWordNeTwo_mul_prod_tail_eq a]
  exact hE

end freeProP

namespace IsDemushkin

/-- *Labute's normal form for $`q = 2` and even rank* (Labute, Theorem 3, case (3)). Let {lean}`r`
be a relator of the free pro-$`2` group on an even number {lean}`n` of generators presenting a
Demushkin group $`G = \langle x_1, \ldots, x_n \mid r\rangle` with $`q(G) = 2`. Then a continuous
automorphism of $`F` carries {lean}`r` to
$`x_1^{2+\alpha} (x_1, x_2) x_3^{q'} (x_3, x_4) \cdots (x_{n-1}, x_n)`, where
$`\alpha \in \mathbb{Z}_2` is divisible by $`4` and $`q' = 0`, Labute's level $`f = \infty`, or
$`q' = 2^f` for some $`f \ge 2`. The last factor is the $`q \ne 2` word
$`x_3^{q'} (x_3, x_4) \cdots (x_{n-1}, x_n)` on $`n - 2` letters, read on the generators shifted by
two. -/
theorem exists_continuousMulEquiv_apply_eq_padicPow_mul_labuteComm_mul_demushkinWordNeTwo {n : ℕ}
    (hn : Even n) {r : freeProP 2 (Fin n)}
    (hG : IsDemushkin 2 (presentedProP 2 (Fin n) {r})) (hq : demushkinQ hG = 2) :
    ∃ (e : freeProP 2 (Fin n) ≃ₜ* freeProP 2 (Fin n)) (α : ℤ_[2]) (q : ℕ),
      (4 : ℤ_[2]) ∣ α ∧ (q = 0 ∨ ∃ f, 2 ≤ f ∧ q = 2 ^ f) ∧
        e r = (isProP_freeProP 2 (Fin n)).padicPow (freeProPGen 2 n 0) (2 + α) *
          labuteComm (freeProPGen 2 n 0) (freeProPGen 2 n 1) *
          demushkinWordNeTwo q (n - 2) fun i ↦ freeProPGen 2 n (i + 2) := by
  have hr := hG.mem_proPFrattini_of_presentedProP_singleton
  -- A Demushkin group has positive rank, so `n ≥ 2`.
  have hn0 : 0 < n := by
    have := hG.demushkinRank_pos
    rwa [demushkinRank_presentedProP (Set.singleton_subset_iff.2 hr) hG, Nat.card_fin] at this
  have hn2 : 2 ≤ n := by
    obtain ⟨m, hm⟩ := hn
    omega
  have hr₁ : r ∈ pLowerCentralSeries 2 (freeProP 2 (Fin n)) 1 :=
    (pLowerCentralSeries_one_eq_proPFrattini Nat.prime_two).symm.le hr
  -- Since `q(G) = 2`, the degree-one form of `r` is not alternating, and the normal form modulo
  -- `λ_2(F)` carries the class of `r` to that of `x₁² (x₁, x₂) (x₃, x₄) ⋯ (x_{n-1}, x_n)`.
  obtain ⟨e₀, he₀⟩ := hG.exists_continuousMulEquiv_gradedMap_eq_gradedMk_demushkinWordTwoEven hr
    (ContinuousMulEquiv.refl _) (hG.exists_cupFp_self_ne_zero_iff_demushkinQ_eq_two.2 hq) hn
    (dvd_zero 4) le_rfl
  have hmem : e₀ r ∈ pLowerCentralSeries 2 (freeProP 2 (Fin n)) 1 :=
    e₀.toContinuousMonoidHom.toMonoidHom.map_pLowerCentralSeries_le
      e₀.toContinuousMonoidHom.continuous 1 ⟨r, hr₁, rfl⟩
  have h₀ : gradedMk 2 (freeProP 2 (Fin n)) 1 ⟨e₀ r, hmem⟩ =
      gradedMk 2 (freeProP 2 (Fin n)) 1 ⟨demushkinWordTwoEven 0 2 n (freeProPGen 2 n),
        demushkinWordTwoEven_mem_pLowerCentralSeries_one (dvd_zero 2) two_pos n _⟩ := by
    rw [← he₀, gradedMap_gradedMk]
    rfl
  have h : gradedMk 2 (freeProP 2 (Fin n)) 1 ⟨e₀ r, hmem⟩ =
      gradedMk 2 (freeProP 2 (Fin n)) 1 ⟨demushkinWordNeTwo 2 n (freeProPGen 2 n),
        demushkinWordNeTwo_mem_pLowerCentralSeries_one dvd_rfl n _⟩ :=
    h₀.trans
      (gradedMk_demushkinWordTwoEven_eq_gradedMk_demushkinWordNeTwo (dvd_zero 2) le_rfl hn2 _)
  -- The exact form of a relator with that class.
  obtain ⟨e, α, q, hα, hq', he⟩ :=
    freeProP.exists_continuousMulEquiv_apply_eq_padicPow_mul_labuteComm_mul_demushkinWordNeTwo hn
      ⟨e₀ r, hmem⟩ h
  exact ⟨e₀.trans e, α, q, hα, hq', by rw [ContinuousMulEquiv.trans_apply]; exact he⟩

/-- *Labute's normal form for a Demushkin group of even rank with $`q = 2`, intrinsic form* (Labute,
Theorem 3, case (3)). A Demushkin group {lean}`G` at $`p = 2` of even rank $`n` =
{lean}`demushkinRank hG` with $`q(G) = 2` is topologically isomorphic to
$`\langle x_1, \ldots, x_n \mid x_1^{2+\alpha} (x_1, x_2) x_3^{q'} (x_3, x_4) \cdots (x_{n-1}, x_n)\rangle`
for some $`\alpha \in 4\mathbb{Z}_2` and some $`q'` which is $`0` or $`2^f` with $`f \ge 2`. -/
theorem exists_continuousMulEquiv_presentedProP_padicPow_mul_labuteComm_mul_demushkinWordNeTwo
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [TotallyDisconnectedSpace G] (hG : IsDemushkin 2 G) (hn : Even (demushkinRank hG))
    (hq : demushkinQ hG = 2) :
    ∃ (α : ℤ_[2]) (q : ℕ), (4 : ℤ_[2]) ∣ α ∧ (q = 0 ∨ ∃ f, 2 ≤ f ∧ q = 2 ^ f) ∧
      Nonempty (G ≃ₜ* presentedProP 2 (Fin (demushkinRank hG))
        {(isProP_freeProP 2 (Fin (demushkinRank hG))).padicPow
            (freeProPGen 2 (demushkinRank hG) 0) (2 + α) *
          labuteComm (freeProPGen 2 (demushkinRank hG) 0) (freeProPGen 2 (demushkinRank hG) 1) *
          demushkinWordNeTwo q (demushkinRank hG - 2) fun i ↦
            freeProPGen 2 (demushkinRank hG) (i + 2)}) := by
  obtain ⟨r, hr, ⟨e⟩⟩ := hG.exists_mem_proPFrattini_continuousMulEquiv_presentedProP_fin
  have : Nonempty (Fin (demushkinRank hG)) := ⟨⟨0, hG.demushkinRank_pos⟩⟩
  have hG' : IsDemushkin 2 (presentedProP 2 (Fin (demushkinRank hG)) {r}) :=
    isDemushkin_of_nondegenerate_degreeOneForm hr (ContinuousMulEquiv.refl _)
      (hG.nondegenerate_degreeOneForm hr e)
  have hq' : demushkinQ hG' = 2 := (demushkinQ_congr hG' hG e).trans hq
  obtain ⟨e', α, q, hα, hq'', he'⟩ :=
    exists_continuousMulEquiv_apply_eq_padicPow_mul_labuteComm_mul_demushkinWordNeTwo hn hG' hq'
  exact ⟨α, q, hα, hq'', ⟨e.symm.trans (presentedProP.congrSingleton e' he')⟩⟩

end IsDemushkin

end TauCeti
