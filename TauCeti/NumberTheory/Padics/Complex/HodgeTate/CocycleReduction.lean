/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.Complex.HodgeTate.Frame
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.NumberTheory.Padics.PadicIntegers
import TauCeti.NumberTheory.Padics.Complex.HodgeTate.Continuity
import TauCeti.Topology.Instances.Matrix

set_option doc.verso true

/-!
# Eventual $`p^m`-divisibility of Hodge–Tate cocycles

For a $`1`-cocycle $`c : \Gamma \to T` of a finite free $`\mathbb{Z}_p`-representation occurring as
the off-diagonal block of an extension $`\sigma` on $`T \times \mathbb{Z}_p` with a column
Hodge–Tate frame ({name}`PadicComplex.IsHodgeTateFrame`), $`c(g)` is eventually divisible by $`p^m`
near $`1` along a monoid homomorphism $`j` from $`\Gamma` to
$`\operatorname{Gal}(\operatorname{PadicAlgCl}(p) / \mathbb{Q}_p)`.

## References

* S. Bloch and K. Kato, _L-functions and Tamagawa numbers of motives_, in *The Grothendieck
  Festschrift*, Vol. I, Progr. Math. *86* (1990), 333–400, §3.8.

## Provenance

Adapted from grh-lean (https://github.com/lsernau/grh-lean at commit
[72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026 Anthropic,
PBC), file [src/Lib/PadicHodge/BlochKato.lean][BlochKato]
(the source's lemma on eventual divisibility of crystalline cocycles by powers of $`p`).

[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
[BlochKato]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/PadicHodge/BlochKato.lean
-/

public section

open Topology Filter Module Matrix

namespace PadicComplex

variable {p : ℕ} [hp : Fact p.Prime] {Γ T ι : Type*} [Monoid Γ]
  [AddCommGroup T] [Module ℤ_[p] T] [Fintype ι] [DecidableEq ι]
  {j : Γ →* (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)}

/-- If an extension representation {lean}`σ` on $`T \times \mathbb{Z}_p` with
{lean}`∀ g, (σ g (0, 1)).fst = c g` admits a column Hodge–Tate frame {lean}`P` of weights {lean}`k`
in {lean}`e.prod (Basis.singleton Unit ℤ_[p])`, then for every $`m : \mathbb{N}`, $`c(g)` is
divisible by $`p^m` in {lean}`T` for all $`g` near $`1` along {lean}`j`. -/
theorem eventually_exists_pow_smul_of_isHodgeTateFrame
    (e : Basis ι ℤ_[p] T) {c : Γ → T} (σ : Representation ℤ_[p] Γ (T × ℤ_[p]))
    (hc : ∀ g : Γ, (σ g (0, 1)).fst = c g) {P : Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℂ_[p]}
    {k : ι ⊕ Unit → ℤ}
    (hP : IsHodgeTateFrame j σ ((algebraMap ℚ_[p] ℂ_[p]).comp (algebraMap ℤ_[p] ℚ_[p]))
      (e.prod (Basis.singleton Unit ℤ_[p])) P k) (m : ℕ) :
    ∀ᶠ g in comap j (𝓝 1), ∃ y : T, c g = (p : ℤ_[p]) ^ m • y := by
  have hlim : ∀ i : ι, Tendsto (fun g : Γ ↦ ‖algebraMap ℚ_[p] ℂ_[p] (e.repr (c g) i)‖)
      (comap j (𝓝 1)) (𝓝 0) := fun i ↦ by
    have hentry := Matrix.tendsto_iff_tendsto_apply.mp
      (tendsto_toMatrix_map_of_isHodgeTateFrame hP) (.inl i) (.inr ())
    have hnorm := hentry.norm
    simpa [Matrix.map_apply, LinearMap.toMatrix_apply, hc, Matrix.one_apply_ne] using hnorm
  have hsmall : ∀ᶠ g in comap j (𝓝 1), ∀ i : ι,
      ‖algebraMap ℚ_[p] ℂ_[p] (e.repr (c g) i)‖ ≤ (p : ℝ) ^ (-(m : ℤ)) :=
    eventually_all.mpr fun i ↦
      (hlim i).eventually_le_const (zpow_pos (Nat.cast_pos.mpr hp.out.pos) _)
  filter_upwards [hsmall] with g hg
  have h_dvd (i : ι) : (p : ℤ_[p]) ^ m ∣ e.repr (c g) i := by
    have h1 := hg i
    rw [norm_algebraMap', PadicInt.norm_coe] at h1
    exact Ideal.mem_span_singleton.mp ((PadicInt.norm_le_pow_iff_mem_span_pow _ m).mp h1)
  choose y hy using h_dvd
  exact ⟨e.equivFun.symm y, e.ext_elem fun i ↦ by simp [hy, Finsupp.single_apply]⟩

end PadicComplex
