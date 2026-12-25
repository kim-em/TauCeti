/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Units.Regulator
public import TauCeti.NumberTheory.NumberField.Units.Log.Embedding
import Mathlib.Data.Fin.Tuple.Sort
import TauCeti.Algebra.Module.ZLattice.GaugeBasis
import TauCeti.Algebra.Order.BigOperators.Factorial
import TauCeti.NumberTheory.GeometryOfNumbers.MinkowskiSecond
import TauCeti.NumberTheory.NumberField.Units.Log.Ball
import scripts.DocRoles

set_option doc.verso true

/-!
# Fundamental systems of units of bounded height

A family of units $`\varepsilon` of a number field $`K` is a fundamental system when, together with
the torsion subgroup, it generates the units:
$`\operatorname{closure}(\operatorname{range} \varepsilon) \sqcup \operatorname{torsion}(K) = \top`.
This happens exactly when the logarithmic embeddings of the $`\varepsilon i` span the unit lattice
over $`\mathbb{Z}`, so every $`\mathbb{Z}`-basis of the unit lattice lifts to a fundamental system.

A family $`u` of $`\operatorname{rank} K` units with linearly independent logarithmic embeddings
need not be a fundamental system: it may generate a subgroup of finite index greater than one.
Cassels' basis lemma, applied to the unit lattice and the $`\mathcal{l}^1` unit ball of the
logarithmic space, replaces $`u` by a fundamental system $`\varepsilon` whose logarithmic embeddings
are almost as short in the $`\mathcal{l}^1` norm. When the $`\mathcal{l}^1` norms of the $`u(j)`
increase with $`j`, the $`j`-th member of $`\varepsilon` is at most
{forward_lean}`max 1 ((j + 1) / 2)` times as long as $`u(j)`
({name}`ZLattice.exists_basis_gauge_le_max_one_mul`), so the product of the norms grows at most by
$`r! / 2^{r - 1}`, where $`r = \operatorname{rank} K`. The height of a unit is bounded by the
$`\mathcal{l}^1` norm of its logarithmic embedding, so this bounds the product of the heights of
$`\varepsilon` by $`r! / 2^{r - 1}` times the product of the $`\mathcal{l}^1` norms of the $`u(j)`.
That product does not depend on the order of the $`u(j)`, so after sorting $`u` by $`\mathcal{l}^1`
norm the product bounds hold for every independent family.

Units realizing the successive minima of the unit lattice with respect to the $`\mathcal{l}^1` ball
are independent, and Minkowski's second theorem bounds the product of their $`\mathcal{l}^1` norms
by $`r! \cdot \operatorname{regulator}(K)`, since the $`\mathcal{l}^1` ball has volume $`2^r / r!`.
For such $`u` the product bound becomes Bugeaud and Győry's reduced fundamental system,
$`\prod_i \operatorname{absLogHeight}_1(\varepsilon(i)) \le \frac{(r!)^2}{2^{r - 1} \cdot [K : \mathbb{Q}]^r} \cdot \operatorname{regulator}(K)`.
Hadamard's bound
{name (scope := "TauCeti.NumberTheory.NumberField.Units.Regulator.Height")}`TauCeti.NumberField.Units.regulator_le_prod_absLogHeight₁`
holds for every fundamental system, so this $`\varepsilon` satisfies both bounds.

## Main results

* {forward}`TauCeti.NumberField.Units.span_logEmbedding_eq_unitLattice_iff`: a family of units is a
  fundamental system exactly when its logarithmic embeddings span the unit lattice.
* {forward}`TauCeti.NumberField.Units.closure_sup_torsion_eq_top_of_basis`: units whose logarithmic
  embeddings form a $`\mathbb{Z}`-basis of the unit lattice are a fundamental system.
* {forward}`TauCeti.NumberField.Units.exists_fundSystem_sum_abs_logEmbedding_le_max_one_mul`: a
  fundamental system whose $`j`-th member has $`\mathcal{l}^1` norm at most
  {forward_lean}`max 1 ((j + 1) / 2)` times that of the $`j`-th member of a given independent family
  with increasing $`\mathcal{l}^1` norms.
* {forward}`TauCeti.NumberField.Units.exists_fundSystem_prod_logHeight₁_le_of_isMaxRank` and
  {forward}`TauCeti.NumberField.Units.exists_fundSystem_prod_absLogHeight₁_le_of_isMaxRank`: the
  resulting bounds for the product of the heights of the fundamental system.
* {forward}`TauCeti.NumberField.Units.exists_isMaxRank_prod_sum_abs_logEmbedding_le`: Minkowski's
  second theorem for the unit lattice and the $`\mathcal{l}^1` ball, giving independent units whose
  $`\mathcal{l}^1` norms have product at most $`r! \cdot \operatorname{regulator}(K)`.
* {forward}`TauCeti.NumberField.Units.exists_fundSystem_prod_logHeight₁_le` and
  {forward}`TauCeti.NumberField.Units.exists_fundSystem_prod_absLogHeight₁_le`: a reduced
  fundamental system, whose product of heights is bounded by the regulator.

## References

* J. W. S. Cassels, _An Introduction to the Geometry of Numbers_, Springer, 1959, Chapter V,
  Lemma 8.
* Y. Bugeaud and K. Győry, _Bounds for the solutions of unit equations_, Acta Arith. *74*
  (1996), 67–80, §3, Lemma 1.
* J. W. S. Cassels, _An Introduction to the Geometry of Numbers_, Springer, 1959, Chapter VIII
  (Minkowski's second theorem).

The construction follows Ralf Stephan's Apache-2.0 formalization in
[rwst/Subspace-Theorems](https://github.com/rwst/Subspace-Theorems)
([ArithmeticHeights/Regulator.lean][Regulator], the lemma showing that a family whose logarithmic
embeddings span the unit lattice generates the units together with the torsion subgroup and the
proof of
{forward (full := TauCeti.NumberField.Units.exists_fundSystem_prod_absLogHeight₁_le)}`exists_fundSystem_prod_absLogHeight₁_le`).

[Regulator]: https://github.com/rwst/Subspace-Theorems/blob/c98e05fbc89b/ArithmeticHeights/Regulator.lean
-/

public section

open Height Module NumberField NumberField.Units NumberField.Units.dirichletUnitTheorem
open scoped NumberField

namespace TauCeti.NumberField.Units

variable {K : Type*} [Field K] [NumberField K]

/-! ### Fundamental systems and bases of the unit lattice -/

/-- A family of units generates the units together with the torsion subgroup exactly when the
logarithmic embeddings of its members span the unit lattice over $`\mathbb{Z}`. -/
theorem span_logEmbedding_eq_unitLattice_iff {ι : Type*} (ε : ι → (𝓞 K)ˣ) :
    Submodule.span ℤ (Set.range fun i ↦ logEmbedding K (Additive.ofMul (ε i))) =
        unitLattice K ↔
      Subgroup.closure (Set.range ε) ⊔ torsion K = ⊤ := by
  have hspan :
      (Submodule.span ℤ (Set.range fun i ↦ logEmbedding K (Additive.ofMul (ε i)))).toAddSubgroup =
        (Subgroup.closure (Set.range ε)).toAddSubgroup.map (logEmbedding K) := by
    rw [Subgroup.toAddSubgroup_closure, AddMonoidHom.map_closure,
      ← Submodule.span_int_eq_addSubgroupClosure]
    congr
    ext
    simp
  have hlat : (unitLattice K).toAddSubgroup = (⊤ : AddSubgroup (Additive (𝓞 K)ˣ)).map
      (logEmbedding K) := by
    ext
    simp [unitLattice]
  rw [← Submodule.toAddSubgroup_inj, hspan, hlat, AddSubgroup.map_eq_map_iff, logEmbedding_ker]
  simp [← map_sup]

/-- Units whose logarithmic embeddings form a $`\mathbb{Z}`-basis of the unit lattice generate the
units together with the torsion subgroup. -/
theorem closure_sup_torsion_eq_top_of_basis {ι : Type*} (b : Basis ι ℤ (unitLattice K))
    {ε : ι → (𝓞 K)ˣ} (hε : ∀ i, logEmbedding K (Additive.ofMul (ε i)) = b i) :
    Subgroup.closure (Set.range ε) ⊔ torsion K = ⊤ := by
  have h : (fun i ↦ logEmbedding K (Additive.ofMul (ε i))) = (unitLattice K).subtype ∘ b :=
    funext hε
  rw [← span_logEmbedding_eq_unitLattice_iff, h, Set.range_comp, ← Submodule.map_span, b.span_eq]
  simp

/-! ### Fundamental systems of controlled $`\mathcal{l}^1` norm -/

open Classical in
/-- *A fundamental system from an increasing independent family of units.* If the logarithmic
embeddings of $`u 0, \ldots, u (r - 1)` are linearly independent and their $`\mathcal{l}^1` norms
increase, as they do for units realizing the successive minima of the unit lattice with respect to
the $`\mathcal{l}^1` ball, some fundamental system $`\varepsilon` satisfies
$`\|\log \varepsilon(j)\|_1 \le \max(1, (j + 1) / 2) \cdot \|\log u(j)\|_1` for every $`j`. -/
theorem exists_fundSystem_sum_abs_logEmbedding_le_max_one_mul {u : Fin (rank K) → (𝓞 K)ˣ}
    (hu : IsMaxRank u)
    (hmono : Monotone fun i ↦ ∑ w, |logEmbedding K (Additive.ofMul (u i)) w|) :
    ∃ ε : Fin (rank K) → (𝓞 K)ˣ, Subgroup.closure (Set.range ε) ⊔ torsion K = ⊤ ∧
      ∀ j, ∑ w, |logEmbedding K (Additive.ofMul (ε j)) w| ≤
        max 1 ((((j : ℕ) : ℝ) + 1) / 2) * ∑ w, |logEmbedding K (Additive.ofMul (u j)) w| := by
  obtain ⟨b, hb⟩ := ZLattice.exists_basis_gauge_le_max_one_mul (unitLattice K)
    (convex_logBall K) (fun x ↦ (neg_mem_logBall K x).2) (absorbent_logBall K)
    (Units.finrank_eq_rank K).symm (a := fun i ↦ logEmbedding K (Additive.ofMul (u i)))
    (fun i ↦ logEmbedding_mem_unitLattice _) hu (by simpa only [gauge_logBall] using hmono)
  choose ε hε using fun j ↦ mem_unitLattice_iff.1 (b j).property
  refine ⟨ε, closure_sup_torsion_eq_top_of_basis b hε, fun j ↦ ?_⟩
  simpa only [gauge_logBall, hε] using hb j

/-! ### Fundamental systems of controlled height -/

open Classical in
/-- *A fundamental system of controlled height.* If the logarithmic embeddings of
$`u 0, \ldots, u (r - 1)` are linearly independent, where $`r = \operatorname{rank} K`, some
fundamental system $`\varepsilon` has
$`\prod_i \operatorname{logHeight}_1(\varepsilon(i)) \le \frac{r!}{2^{r - 1}} \cdot \prod_i \|\log u(i)\|_1`,
where $`\|\log x\|_1` is the $`\mathcal{l}^1` norm of the logarithmic embedding of $`x`. -/
theorem exists_fundSystem_prod_logHeight₁_le_of_isMaxRank {u : Fin (rank K) → (𝓞 K)ˣ}
    (hu : IsMaxRank u) :
    ∃ ε : Fin (rank K) → (𝓞 K)ˣ, Subgroup.closure (Set.range ε) ⊔ torsion K = ⊤ ∧
      ∏ i, logHeight₁ (ε i : K) ≤ ((rank K).factorial : ℝ) / 2 ^ (rank K - 1) *
        ∏ i, ∑ w, |logEmbedding K (Additive.ofMul (u i)) w| := by
  let n : Fin (rank K) → ℝ := fun i ↦ ∑ w, |logEmbedding K (Additive.ofMul (u i)) w|
  obtain ⟨ε, hε, hle⟩ := exists_fundSystem_sum_abs_logEmbedding_le_max_one_mul
    (u := u ∘ Tuple.sort n) (hu.comp _ (Tuple.sort n).injective) (Tuple.monotone_sort n)
  refine ⟨ε, hε, ?_⟩
  rw [← Equiv.prod_comp (Tuple.sort n) n, ← prod_max_one_add_one_div_two,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun i _ ↦ zero_le_logHeight₁ _) fun i _ ↦ ?_
  exact (logHeight₁_le_sum_abs_logEmbedding (ε i)).trans (hle i)

open Classical in
/-- *A fundamental system of controlled absolute height.* If the logarithmic embeddings of
$`u 0, \ldots, u (r - 1)` are linearly independent, where $`r = \operatorname{rank} K`, some
fundamental system $`\varepsilon` has
$`\prod_i \operatorname{absLogHeight}_1(\varepsilon(i)) \le \frac{r!}{2^{r - 1} \cdot [K : \mathbb{Q}]^r} \cdot \prod_i \|\log u(i)\|_1`,
where $`\|\log x\|_1` is the $`\mathcal{l}^1` norm of the logarithmic embedding of $`x`. -/
theorem exists_fundSystem_prod_absLogHeight₁_le_of_isMaxRank {u : Fin (rank K) → (𝓞 K)ˣ}
    (hu : IsMaxRank u) :
    ∃ ε : Fin (rank K) → (𝓞 K)ˣ, Subgroup.closure (Set.range ε) ⊔ torsion K = ⊤ ∧
      ∏ i, absLogHeight₁ (ε i : K) ≤
        ((rank K).factorial : ℝ) / (2 ^ (rank K - 1) * (finrank ℚ K : ℝ) ^ rank K) *
          ∏ i, ∑ w, |logEmbedding K (Additive.ofMul (u i)) w| := by
  obtain ⟨ε, hε, hle⟩ := exists_fundSystem_prod_logHeight₁_le_of_isMaxRank hu
  refine ⟨ε, hε, ?_⟩
  have hd : (0 : ℝ) < finrank ℚ K := Nat.cast_pos.mpr finrank_pos
  simp_rw [absLogHeight₁_eq_div, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  rw [div_le_iff₀ (by positivity)]
  calc ∏ i, logHeight₁ (ε i : K) ≤ _ := hle
    _ = _ := by field_simp

/-! ### Reduced fundamental systems -/

open Classical in
/-- *Minkowski's second theorem for the unit lattice.* There are units $`u 0, \ldots, u (r - 1)`,
where $`r = \operatorname{rank} K`, with linearly independent logarithmic embeddings and
$`\prod_i \|\log u(i)\|_1 \le r! \cdot \operatorname{regulator}(K)`, where $`\|\log x\|_1` is the
$`\mathcal{l}^1` norm of the logarithmic embedding of $`x`. This is Minkowski's second theorem for
the unit lattice and the $`\mathcal{l}^1` unit ball {lean}`logBall K`, whose volume is $`2^r / r!`.
-/
theorem exists_isMaxRank_prod_sum_abs_logEmbedding_le :
    ∃ u : Fin (rank K) → (𝓞 K)ˣ, IsMaxRank u ∧
      ∏ i, ∑ w, |logEmbedding K (Additive.ofMul (u i)) w| ≤
        (rank K).factorial * regulator K := by
  let B : ConvexBody (logSpace K) :=
    ⟨logBall K, convex_logBall K, isCompact_logBall K, ⟨0, by simp⟩⟩
  have hBc : (B : Set (logSpace K)) = logBall K := ConvexBody.coe_mk _ _ _ _
  have hB : (0 : logSpace K) ∈ interior (B : Set (logSpace K)) :=
    hBc ▸ zero_mem_interior_logBall K
  obtain ⟨a, ha, haL⟩ := ZLattice.exists_linearIndependent_gauge_eq_successiveMin
    (unitLattice K) hB
  have hmink := ZLattice.prod_successiveMin_mul_measureReal_le_two_pow_mul_covolume
    (unitLattice K) (K := B) (hKs := fun x hx ↦ by
      rw [← SetLike.mem_coe, hBc] at hx ⊢
      exact (neg_mem_logBall K x).2 hx)
  -- Reindex the minima by `Fin (rank K)` and lift their witnesses to units.
  let e : Fin (finrank ℝ (logSpace K)) ≃ Fin (rank K) := finCongr (Units.finrank_eq_rank K)
  choose u hu using fun i ↦ mem_unitLattice_iff.1 (haL (e.symm i)).1
  have hprod : ∏ i, ∑ w, |logEmbedding K (Additive.ofMul (u i)) w| =
      ∏ i, ZLattice.successiveMin (unitLattice K) B i := by
    rw [← e.symm.prod_comp]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [hu, ← gauge_logBall, ← hBc, (haL (e.symm i)).2]
  refine ⟨u, ?_, ?_⟩
  · have : (fun i ↦ logEmbedding K (Additive.ofMul (u i))) = a ∘ e.symm := funext hu
    rw [IsMaxRank, this]
    exact ha.comp _ e.symm.injective
  -- Minkowski's bound `(∏ λ) * (2 ^ r / r!) ≤ 2 ^ r * covolume`, divided by `2 ^ r / r!`.
  have hvol : MeasureTheory.volume.real (B : Set (logSpace K)) =
      (2 : ℝ) ^ rank K / (rank K).factorial := by
    rw [MeasureTheory.measureReal_def, hBc, volume_logBall, ENNReal.toReal_ofReal (by positivity)]
  rw [hvol, ← hprod, Units.finrank_eq_rank, ← le_div_iff₀ (by positivity)] at hmink
  -- `regulator K` is by definition the covolume of the unit lattice.
  refine hmink.trans_eq ?_
  rw [regulator]
  field_simp

open Classical in
/-- *A reduced fundamental system* (Bugeaud–Győry). Some fundamental system $`\varepsilon` of units
has
$`\prod_i \operatorname{logHeight}_1(\varepsilon(i)) \le \frac{(r!)^2}{2^{r - 1}} \cdot \operatorname{regulator}(K)`,
where $`r = \operatorname{rank} K`. -/
theorem exists_fundSystem_prod_logHeight₁_le :
    ∃ ε : Fin (rank K) → (𝓞 K)ˣ, Subgroup.closure (Set.range ε) ⊔ torsion K = ⊤ ∧
      ∏ i, logHeight₁ (ε i : K) ≤
        ((rank K).factorial : ℝ) ^ 2 / 2 ^ (rank K - 1) * regulator K := by
  obtain ⟨u, hu, hprod⟩ := exists_isMaxRank_prod_sum_abs_logEmbedding_le (K := K)
  obtain ⟨ε, hε, hle⟩ := exists_fundSystem_prod_logHeight₁_le_of_isMaxRank hu
  refine ⟨ε, hε, hle.trans ?_⟩
  calc ((rank K).factorial : ℝ) / 2 ^ (rank K - 1) *
        ∏ i, ∑ w, |logEmbedding K (Additive.ofMul (u i)) w|
      ≤ ((rank K).factorial : ℝ) / 2 ^ (rank K - 1) * ((rank K).factorial * regulator K) := by
        gcongr
    _ = _ := by ring

open Classical in
/-- *A reduced fundamental system* (Bugeaud–Győry, Lemma 1). Some fundamental system $`\varepsilon`
of units has
$`\prod_i \operatorname{absLogHeight}_1(\varepsilon(i)) \le \frac{(r!)^2}{2^{r - 1} \cdot [K : \mathbb{Q}]^r} \cdot \operatorname{regulator}(K)`,
where $`r = \operatorname{rank} K`. The constant is attained for $`\mathbb{Q}(\sqrt{2})`. By
Hadamard's bound
{name (scope := "TauCeti.NumberTheory.NumberField.Units.Regulator.Height")}`TauCeti.NumberField.Units.regulator_le_prod_absLogHeight₁`,
every fundamental system also has
$`\operatorname{regulator}(K) \le (2 \cdot [K : \mathbb{Q}])^r \cdot \prod_i \operatorname{absLogHeight}_1(\varepsilon(i))`.
-/
theorem exists_fundSystem_prod_absLogHeight₁_le :
    ∃ ε : Fin (rank K) → (𝓞 K)ˣ, Subgroup.closure (Set.range ε) ⊔ torsion K = ⊤ ∧
      ∏ i, absLogHeight₁ (ε i : K) ≤
        ((rank K).factorial : ℝ) ^ 2 / (2 ^ (rank K - 1) * (finrank ℚ K : ℝ) ^ rank K) *
          regulator K := by
  obtain ⟨u, hu, hprod⟩ := exists_isMaxRank_prod_sum_abs_logEmbedding_le (K := K)
  obtain ⟨ε, hε, hle⟩ := exists_fundSystem_prod_absLogHeight₁_le_of_isMaxRank hu
  refine ⟨ε, hε, hle.trans ?_⟩
  calc ((rank K).factorial : ℝ) / (2 ^ (rank K - 1) * (finrank ℚ K : ℝ) ^ rank K) *
        ∏ i, ∑ w, |logEmbedding K (Additive.ofMul (u i)) w|
      ≤ ((rank K).factorial : ℝ) / (2 ^ (rank K - 1) * (finrank ℚ K : ℝ) ^ rank K) *
          ((rank K).factorial * regulator K) := by
        gcongr
    _ = _ := by ring

end TauCeti.NumberField.Units
