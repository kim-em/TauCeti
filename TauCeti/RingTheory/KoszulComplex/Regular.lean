/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Regular.RegularSequence
public import TauCeti.RingTheory.KoszulComplex.Basic
import TauCeti.RingTheory.Regular.RegularSequence
import scripts.DocRoles

set_option doc.verso true

/-!
# Koszul complexes of weakly regular sequences

For a weakly regular sequence $`x = (x_1, \ldots, x_n)` in a commutative ring $`R`, the Koszul
complex $`K(x)` is acyclic in positive degrees: $`H_k(K(x)) = 0` for $`k > 0`. Together with
$`H_0(K(x)) \simeq R / (x_1, \ldots, x_n)` ({name}`TauCeti.koszulComplex.homologyZeroEquivSpan`),
this says that the complex of finite free modules $`K(x)_k = \bigwedge^k R^n` resolves
$`R / (x_1, \ldots, x_n)`.

The proof adjoins one element at a time. For a linear functional $`\varphi : M \to R` and $`x : R`,
the functional $`(m, r) \mapsto \varphi(m) + r x` on $`M \times R` has a Koszul complex, written
$`K(\varphi, x)`: the Koszul complex of $`\varphi` with $`x` adjoined. Writing $`e = (0, 1)`, every
element of $`\bigwedge^{k+1} (M \times R)` is uniquely $`a + e \land b` with
$`a \in \bigwedge^{k+1} M` and $`b \in \bigwedge^k M`, and the Koszul differential is
$`d(a + e \land b) = (d a + x b) - e \land d b`. Hence a cycle $`a + e \land b` of $`K(\varphi, x)`
has $`d b = 0` and $`x b = -d a`. If $`K(\varphi)` is exact at $`\bigwedge^{k+1} M` and $`b` is a
boundary, then $`a + e \land b` is a boundary. In degree $`k + 2` the cycle $`b` is a boundary when
$`H_{k+1}(K(\varphi)) = 0`; in degree one, $`x b \in \varphi(M)` forces $`b \in \varphi(M)` when
$`x` is a nonzerodivisor on $`R / \varphi(M) \simeq H_0(K(\varphi))`. For a weakly regular sequence,
induction on its length provides these hypotheses: the higher homology of the shorter sequence
vanishes, and the last element is a nonzerodivisor on its zeroth homology
$`R / (x_1, \ldots, x_{n-1})`.

## Main declarations

* {forward}`TauCeti.exact_koszulDifferential_coprod_succ`: if $`H_{k+2}(K(\varphi))` and
  $`H_{k+1}(K(\varphi))` both vanish, then adjoining any element $`x` to $`\varphi` gives
  $`H_{k+2}(K(\varphi, x)) = 0`.
* {forward}`TauCeti.exact_koszulDifferential_coprod_zero`: if $`H_1(K(\varphi))` vanishes and $`x`
  is a nonzerodivisor on $`R / \varphi(M)`, then $`H_1(K(\varphi, x)) = 0`.
* {forward}`TauCeti.koszulComplex.exactAt_of_isWeaklyRegular`: *the Koszul complex of a weakly
  regular sequence is acyclic in positive degrees.*

## References

* [The Stacks Project, Tags 0628 and 062F](https://stacks.math.columbia.edu/tag/062F)
-/

public section

noncomputable section

universe u v

namespace TauCeti

variable {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M] [Module R M]

section Adjoin

/-! ### Adjoining one element to a linear functional -/

variable (φ : Module.Dual R M) (x : R)

/-- Writing a cycle {lean}`z` of $`K(\varphi, x)` of degree $`k + 1` as $`a + e \land b`, if $`b` is
a boundary of $`K(\varphi)` and $`K(\varphi)` is exact at $`\bigwedge^{k+1} M`, then {lean}`z` is a
boundary. -/
private theorem mem_range_koszulDifferential_coprod (k : ℕ)
    (hex : Function.Exact (koszulDifferential φ (k + 1)) (koszulDifferential φ k))
    (z : ⋀[R]^(k + 1) (M × R))
    (hz : koszulDifferential (φ.coprod (LinearMap.toSpanSingleton R R x)) k z = 0)
    (hb : exteriorPower.map k (LinearMap.fst R M R)
      (koszulDifferential (LinearMap.snd R M R) k z) ∈ LinearMap.range (koszulDifferential φ k)) :
    z ∈ LinearMap.range
      (koszulDifferential (φ.coprod (LinearMap.toSpanSingleton R R x)) (k + 1)) := by
  obtain ⟨c, hc⟩ := hb
  obtain ⟨u, hu⟩ := (hex (exteriorPower.map (k + 1) (LinearMap.fst R M R) z + x • c)).1 (by
    rw [map_add, map_smul, hc, ← map_fst_koszulDifferential_coprod, hz, map_zero])
  refine ⟨exteriorPower.map (k + 2) (LinearMap.inl R M R) u -
    ExteriorAlgebra.wedgeLeft (LinearMap.inr R M R 1) (k + 1)
      (exteriorPower.map (k + 1) (LinearMap.inl R M R) c), Subtype.ext ?_⟩
  have hu' := congrArg Subtype.val hu
  have hc' := congrArg Subtype.val hc
  simp only [coe_koszulDifferential_apply, exteriorPower.coe_map, Submodule.coe_add,
    Submodule.coe_smul] at hu' hc'
  simp only [coe_koszulDifferential_apply, Submodule.coe_sub, exteriorPower.coe_map,
    ExteriorAlgebra.coe_wedgeLeft_apply, map_sub, ExteriorAlgebra.contractLeft_coprod_map_inl,
    ExteriorAlgebra.contractLeft_coprod_ι_inr_mul, hu', hc', map_add, map_smul]
  conv_rhs => rw [← ExteriorAlgebra.map_inl_map_fst_add_ι_inr_mul_contractLeft_snd
    (z : ExteriorAlgebra R (M × R))]
  abel

/-- *Adjoining an element preserves higher acyclicity.* If the Koszul complex $`K(\varphi)` is exact
at $`\bigwedge^{k+2} M` and at $`\bigwedge^{k+1} M`, then for every $`x : R` the Koszul complex
$`K(\varphi, x)` of the functional $`(m, r) \mapsto \varphi(m) + r x` on $`M \times R` is exact at
$`\bigwedge^{k+2} (M \times R)`. -/
theorem exact_koszulDifferential_coprod_succ (k : ℕ)
    (h₁ : Function.Exact (koszulDifferential φ (k + 2)) (koszulDifferential φ (k + 1)))
    (h₀ : Function.Exact (koszulDifferential φ (k + 1)) (koszulDifferential φ k)) :
    Function.Exact (koszulDifferential (φ.coprod (LinearMap.toSpanSingleton R R x)) (k + 2))
      (koszulDifferential (φ.coprod (LinearMap.toSpanSingleton R R x)) (k + 1)) := by
  refine LinearMap.exact_of_comp_of_mem_range
    (koszulDifferential_comp_koszulDifferential _ (k + 1)) fun z hz ↦
    mem_range_koszulDifferential_coprod φ x (k + 1) h₁ z hz ((h₀ _).1 ?_)
  have hz' := congrArg Subtype.val hz
  simp only [coe_koszulDifferential_apply, ZeroMemClass.coe_zero] at hz'
  refine Subtype.ext ?_
  simp only [coe_koszulDifferential_apply, exteriorPower.coe_map,
    ExteriorAlgebra.contractLeft_map_fst_contractLeft_snd φ x, hz', map_zero, neg_zero,
    ZeroMemClass.coe_zero]

/-- *Adjoining a nonzerodivisor preserves acyclicity in degree one.* If the Koszul complex
$`K(\varphi)` is exact at $`\bigwedge^1 M` and {lean}`x` is a nonzerodivisor on
$`R / \varphi(M) \simeq H_0(K(\varphi))`, then the Koszul complex $`K(\varphi, x)` of the functional
$`(m, r) \mapsto \varphi(m) + r x` on $`M \times R` is exact at $`\bigwedge^1 (M \times R)`. -/
theorem exact_koszulDifferential_coprod_zero (hx : IsSMulRegular (R ⧸ LinearMap.range φ) x)
    (h₀ : Function.Exact (koszulDifferential φ 1) (koszulDifferential φ 0)) :
    Function.Exact (koszulDifferential (φ.coprod (LinearMap.toSpanSingleton R R x)) 1)
      (koszulDifferential (φ.coprod (LinearMap.toSpanSingleton R R x)) 0) := by
  refine LinearMap.exact_of_comp_of_mem_range
    (koszulDifferential_comp_koszulDifferential _ 0) fun z hz ↦
    mem_range_koszulDifferential_coprod φ x 0 h₀ z hz ?_
  set b := exteriorPower.map 0 (LinearMap.fst R M R)
    (koszulDifferential (LinearMap.snd R M R) 0 z)
  have hxb : x • b ∈ LinearMap.range (koszulDifferential φ 0) :=
    ⟨-exteriorPower.map 1 (LinearMap.fst R M R) z, by
      rw [map_neg, neg_eq_iff_add_eq_zero, ← map_fst_koszulDifferential_coprod, hz, map_zero]⟩
  have hrange := map_zeroEquiv_range_koszulDifferential_zero φ
  have h₁ : exteriorPower.zeroEquiv R M b ∈ LinearMap.range φ := by
    refine (isSMulRegular_on_quot_iff_lsmul_comap_le _ _).1 hx ?_
    rw [Submodule.mem_comap, LinearMap.lsmul_apply, ← map_smul, ← hrange]
    exact Submodule.mem_map_of_mem hxb
  rw [← hrange] at h₁
  obtain ⟨y, hy, hyb⟩ := h₁
  rwa [← (exteriorPower.zeroEquiv R M).injective hyb]

end Adjoin

namespace koszulComplex

/-- *The Koszul complex of a weakly regular sequence is acyclic in positive degrees*: if
$`x = (x_0, \ldots, x_{n-1})` is a weakly regular sequence in {lean}`R`, then $`H_{k+1}(K(x)) = 0`
for every {lean}`k`. With {name}`homologyZeroEquivSpan`, the complex of finite free modules $`K(x)`
resolves $`R / (x_0, \ldots, x_{n-1})`. -/
theorem exactAt_of_isWeaklyRegular {n : ℕ} (x : Fin n → R)
    (hx : RingTheory.Sequence.IsWeaklyRegular R (List.ofFn x)) (k : ℕ) :
    (koszulComplex (Fintype.linearCombination R x)).ExactAt (k + 1) := by
  rw [exactAt_succ_iff]
  induction n generalizing k with
  | zero => exact exact_koszulDifferential_of_subsingleton k
  | succ n ih =>
    rw [List.ofFn_succ', List.concat_eq_append, RingTheory.Sequence.isWeaklyRegular_append_iff,
      RingTheory.Sequence.isWeaklyRegular_singleton_iff] at hx
    obtain ⟨hx₁, hx₂⟩ := hx
    set x' : Fin n → R := fun i ↦ x i.castSucc
    have hrange : (Ideal.ofList (List.ofFn x') • ⊤ : Submodule R R) =
        LinearMap.range (Fintype.linearCombination R x') := by
      rw [Fintype.range_linearCombination, smul_eq_mul, Ideal.mul_top, Ideal.ofList_ofFn]
    rw [hrange] at hx₂
    have hexact : ∀ k, Function.Exact
        (koszulDifferential ((Fintype.linearCombination R x').coprod
          (LinearMap.toSpanSingleton R R (x (Fin.last n)))) (k + 1))
        (koszulDifferential ((Fintype.linearCombination R x').coprod
          (LinearMap.toSpanSingleton R R (x (Fin.last n)))) k)
    | 0 => exact_koszulDifferential_coprod_zero _ _ hx₂ (ih x' hx₁ 0)
    | k + 1 => exact_koszulDifferential_coprod_succ _ _ k (ih x' hx₁ (k + 1)) (ih x' hx₁ k)
    refine exact_koszulDifferential_of_retract
      ((LinearMap.pi fun i : Fin n ↦ LinearMap.proj i.castSucc).prod
        (LinearMap.proj (Fin.last n)))
      (LinearMap.pi fun i : Fin (n + 1) ↦ Fin.lastCases (LinearMap.snd R (Fin n → R) R)
        (fun j ↦ LinearMap.proj j ∘ₗ LinearMap.fst R (Fin n → R) R) i) ?_ ?_ k (hexact k)
    · refine LinearMap.ext fun v ↦ funext fun i ↦ ?_
      refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp
    · ext v
      · simp [Fintype.linearCombination_apply, Fin.sum_univ_castSucc, x']
      · simp [Fintype.linearCombination_apply, Fin.sum_univ_castSucc]

end koszulComplex

end TauCeti
