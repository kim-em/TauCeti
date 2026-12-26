/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.GroupTheory.DoubleCoset.Basic
public import TauCeti.RepresentationTheory.Coinduced

set_option doc.verso true

/-!
# Evaluation on character levels in coinduced representations

Let $`\varphi : H \to G` be a group homomorphism and let $`\rho` be a representation of $`H` on
$`V`. A coinduced function satisfies $`f(\varphi(h) g) = \rho(h)(f(g))`. In the character weight
space for a subgroup $`K` it also satisfies $`f(g k) = \chi(k) \cdot f(g)`. Thus its values at
representatives of $`\varphi(H) \backslash G / K` determine it.
Evaluation gives a linear injection into one copy of $`V` for each double coset. Its image consists
of the arrays fixed at each representative by the combined left and right stabilizer action.
This characterization requires no topology, finiteness of stabilizers, or injectivity of $`\varphi`.
It applies before imposing smoothness on coinduced functions, and hence to spaces of smooth
algebraic modular forms of character level. The finite-dimensional consequences are in
{module -checked}`TauCeti.RepresentationTheory.Coinduced.FiniteLevel`.

A separate construction, {forward}`Representation.sum_apply_mem_coindV`, builds coinduced
functions from $`V`: if $`h \in S(g)` exactly when $`g^{-1} (\varphi(h) r) \in K`, then
$`g \mapsto \sum_{h \in S(g)} \rho(h)(v)` lies in {name}`Representation.coindV` of $`\varphi` and
$`\rho`.

## References

* B. H. Gross, _Algebraic modular forms_, Israel J. Math. 113 (1999), §§4–6.
* ShortProof: grh-lean, https://github.com/lsernau/grh-lean, commit
  72fead102f663d5c7a407964a13dc0cf9d977207,
  [grh/src/Lib/Adelic/AutomorphicForms/HeckeEigenforms.lean][grh-HeckeEigenforms]
  ([New.finite\_levelSpace\_smoothFormRep][grh-HeckeEigenforms-304]). The finiteness statement
  follows this source; the proof here uses Mathlib's coinduction and the existing character weight
  spaces.
* {forward}`Representation.sum_apply_mem_coindV` is ported from a helper of
  [New.trace\_eq\_weighted\_sum][rh-DefiniteTrace-203] in
  [src/Lib/Shimura/TraceFormula/DefiniteTrace.lean][rh-DefiniteTrace] of the community Riemann
  hypothesis repository (https://github.com/leanprover-community/riemann-hypothesis, revision
  bc0e48a9c6, Apache 2.0, descending from grh-lean).

[grh-HeckeEigenforms]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Adelic/AutomorphicForms/HeckeEigenforms.lean
[grh-HeckeEigenforms-304]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Adelic/AutomorphicForms/HeckeEigenforms.lean#L304
[rh-DefiniteTrace]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/Lib/Shimura/TraceFormula/DefiniteTrace.lean
[rh-DefiniteTrace-203]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/Lib/Shimura/TraceFormula/DefiniteTrace.lean#L203
-/

public section

namespace Representation

/-- The value of a coinduced function of character level transforms by the representation
on the left and the character on the right. -/
theorem weightSpaceCoind_val_mul_mul {R H G V : Type*} [CommSemiring R] [Monoid H] [Group G]
    [AddCommMonoid V] [Module R V] {ρ : Representation R H V} {φ : H →* G}
    {K : Subgroup G} {χ : K →* R}
    (f : weightSpace ((coind φ ρ).comp K.subtype) χ) (h : H) (x : G) (k : K) :
    f.val.val (φ h * x * k) = χ k • ρ h (f.val.val x) := by
  rw [mem_weightSpace_coind_comp_subtype_iff.mp f.property k (φ h * x),
    mem_coindV.mp f.val.property]

section Stabilizer

variable {R H G V : Type*} [CommSemiring R] [Group H] [Group G]
  [AddCommMonoid V] [Module R V]
  (ρ : Representation R H V) (φ : H →* G) {K : Subgroup G} (χ : K →* R)

/-- Transporting a value fixed by the double coset stabilizer of {lean}`x` gives the same result for
any two left-right factorizations of a point in the double coset of {lean}`x`. -/
theorem smul_apply_eq_of_mul_mul_eq_of_stabilizer_fixed {x : G} {v : V}
    (hv : ∀ (h : H) (k : K), φ h * x * k = x → χ k • ρ h v = v)
    {a b : H} {u w : K} (he : φ a * x * u = φ b * x * w) : χ u • ρ a v = χ w • ρ b v := by
  have hstab : φ (b⁻¹ * a) * x * (u * w⁻¹ : K) = x := by
    simp only [map_mul, map_inv, Subgroup.coe_mul, Subgroup.coe_inv]
    calc
      _ = (φ b)⁻¹ * (φ a * x * u) * (w : G)⁻¹ := by group
      _ = x := by rw [he]; group
  have hk : χ w * χ (u * w⁻¹) = χ u := by
    rw [mul_comm, ← map_mul, inv_mul_cancel_right]
  simpa only [map_smul, smul_smul, hk, ← mul_apply_eq_comp, ← map_mul, mul_inv_cancel_left]
    using congrArg (fun z ↦ χ w • ρ b z) (hv (b⁻¹ * a) (u * w⁻¹) hstab)

end Stabilizer

section Evaluation

variable {R H G V : Type*} [CommSemiring R] [Group H] [Group G]
  [AddCommMonoid V] [Module R V]
  (ρ : Representation R H V) (φ : H →* G) {K : Subgroup G} (χ : K →* R)
  (c : DoubleCoset.Quotient (φ.range : Set G) K → G)

/-- Evaluation of a coinduced function of character level at a family of double coset
representatives. This is injective when {lean}`c` represents every class. -/
def weightSpaceCoindEval :
    weightSpace ((coind φ ρ).comp K.subtype) χ →ₗ[R]
      (DoubleCoset.Quotient (φ.range : Set G) K → V) :=
  LinearMap.pi fun q ↦ (LinearMap.proj (c q)).comp
    ((coindV φ ρ).subtype.comp
      (weightSpace ((coind φ ρ).comp K.subtype) χ).subtype)

/-- Evaluation at {lean}`q` is the value of the underlying function at {lean}`c q`. -/
-- Evaluate before `MonoidHom.coe_range` normalizes the dependent double coset index type.
@[simp↓]
theorem weightSpaceCoindEval_apply
    (f : weightSpace ((coind φ ρ).comp K.subtype) χ)
    (q : DoubleCoset.Quotient (φ.range : Set G) K) :
    weightSpaceCoindEval ρ φ χ c f q = f.val.val (c q) := (rfl)

/-- Two coinduced functions of the same character level agree if they agree at representatives
of every double coset. -/
theorem weightSpace_coind_ext
    (hc : ∀ q, DoubleCoset.mk φ.range K (c q) = q)
    {f g : weightSpace ((coind φ ρ).comp K.subtype) χ}
    (hfg : ∀ q, f.val.val (c q) = g.val.val (c q)) : f = g := by
  apply Subtype.ext
  apply Subtype.ext
  funext x
  obtain ⟨⟨h, k⟩, hx⟩ := φ.exists_eq_mul_doubleCosetRep_mul hc x
  rw [hx, weightSpaceCoind_val_mul_mul f, weightSpaceCoind_val_mul_mul g, hfg]

/-- Evaluation on double coset representatives is injective on the character level of a
coinduced representation. -/
theorem weightSpaceCoindEval_injective
    (hc : ∀ q, DoubleCoset.mk φ.range K (c q) = q) :
    Function.Injective (weightSpaceCoindEval ρ φ χ c) := by
  intro f g hfg
  exact weightSpace_coind_ext ρ φ χ c hc fun q ↦ congrFun hfg q

variable {c}

/-- An array of values at double-coset representatives comes from a form of character level
exactly when each value is fixed by the combined action of its left and right stabilizer. -/
theorem mem_range_weightSpaceCoindEval_iff
    (hc : ∀ q, DoubleCoset.mk φ.range K (c q) = q)
    {m : DoubleCoset.Quotient (φ.range : Set G) K → V} :
    m ∈ Set.range (weightSpaceCoindEval ρ φ χ c) ↔
      ∀ q (h : H) (k : K), φ h * c q * k = c q → χ k • ρ h (m q) = m q := by
  constructor
  · rintro ⟨f, rfl⟩ q h k hstab
    have he := weightSpaceCoind_val_mul_mul f h (c q) k
    rw [hstab] at he
    simpa only [weightSpaceCoindEval_apply] using he.symm
  · intro hm
    let F (g : G) := χ (φ.exists_eq_mul_doubleCosetRep_mul hc g).choose.2 •
      ρ (φ.exists_eq_mul_doubleCosetRep_mul hc g).choose.1 (m (DoubleCoset.mk φ.range K g))
    -- Compare two factorizations by applying the stabilizer relation at their common class.
    have heval (q) (h : H) (k : K) : F (φ h * c q * k) = χ k • ρ h (m q) := by
      let g := φ h * c q * k
      have hclass : DoubleCoset.mk φ.range K (c q) = DoubleCoset.mk φ.range K g :=
        DoubleCoset.eq.mpr ⟨φ h, ⟨h, rfl⟩, k, k.property, rfl⟩
      have hg : DoubleCoset.mk φ.range K g = q := hclass.symm.trans (hc q)
      let p := (φ.exists_eq_mul_doubleCosetRep_mul hc g).choose
      have hp : g = φ p.1 * c q * p.2 := hg ▸ (φ.exists_eq_mul_doubleCosetRep_mul hc g).choose_spec
      calc
        F g = χ p.2 • ρ p.1 (m q) := by simp only [F, p, hg]
        _ = χ k • ρ h (m q) := ρ.smul_apply_eq_of_mul_mul_eq_of_stabilizer_fixed φ χ (hm q) hp.symm
    have hF : F ∈ coindV φ ρ := by
      rw [mem_coindV]
      intro h g
      obtain ⟨⟨a, k⟩, hg⟩ := φ.exists_eq_mul_doubleCosetRep_mul hc g
      generalize DoubleCoset.mk φ.range K g = q at hg
      rw [hg, heval, map_smul]
      simpa only [map_mul, mul_assoc, mul_apply_eq_comp] using heval q (h * a) k
    refine ⟨⟨⟨F, hF⟩, mem_weightSpace_coind_comp_subtype_iff.mpr fun k g ↦ ?_⟩, ?_⟩
    · obtain ⟨⟨a, u⟩, hg⟩ := φ.exists_eq_mul_doubleCosetRep_mul hc g
      generalize DoubleCoset.mk φ.range K g = q at hg
      have hright : F (g * k) = χ k • F g := by
        rw [hg, heval]
        simpa only [Subgroup.coe_mul, mul_assoc, map_mul, mul_smul, mul_comm (χ u)] using
          heval q a (u * k)
      exact hright
    · funext q
      rw [weightSpaceCoindEval_apply]
      simpa only [map_one, one_mul, Subgroup.coe_one, mul_one, one_smul, one_apply_eq_self]
        using heval q 1 1

end Evaluation

section Sum

variable {R H G V : Type*} [CommSemiring R] [Group H] [Group G] [AddCommMonoid V] [Module R V]
  {φ : H →* G} {ρ : Representation R H V} {K : Subgroup G}

/-- Let $`S(g)` be finite sets of elements of {lean}`H` with
$`h \in S(g) \leftrightarrow g^{-1} \cdot (\varphi(h) \cdot r) \in K`. Then for every $`v \in V` the
function {lean}`fun g ↦ ∑ h ∈ S g, ρ h v` is equivariant along {lean}`φ`. -/
theorem sum_apply_mem_coindV (r : G) (S : G → Finset H)
    (h_mem_S : ∀ (g : G) (h : H), h ∈ S g ↔ g⁻¹ * (φ h * r) ∈ K) (v : V) :
    (fun g ↦ ∑ h ∈ S g, ρ h v) ∈ coindV φ ρ := by
  intro h g
  rw [map_sum]
  -- left multiplication by `h⁻¹` matches `S (φ h * g)` with `S g`
  refine Finset.sum_equiv (.mulLeft h⁻¹) (fun δ ↦ ?_) (fun δ _ ↦ ?_)
  · simp only [Equiv.coe_mulLeft, h_mem_S, map_mul, map_inv, mul_inv_rev, mul_assoc]
  · rw [Equiv.coe_mulLeft, map_mul, mul_apply_eq_comp, self_inv_apply]

end Sum

end Representation
