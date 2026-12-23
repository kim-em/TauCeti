/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Module.HahnBanach
import scripts.DocRoles

set_option doc.verso true

/-!
# Lions' representation theorem

Lax–Milgram solves $`B u v = \mathcal{l} v` when the bilinear form $`B` is defined and coercive on a
single Hilbert space. *Lions' representation theorem* is the version in which the solution and the
test vectors live in different spaces: the solution $`u` is sought in a Hilbert space $`H`, while
the test vectors $`\varphi` range over a vector space $`\Phi`, which need carry no topology, that is
mapped into $`H` by $`j`. The form $`E \varphi u` must be continuous in $`u` for each fixed
$`\varphi`, and coercive on the diagonal, $`c p(\varphi)^2 \le E \varphi (j \varphi)`, for a
function $`p : \Phi \to \mathbb{R}` dominating $`\|j \varphi\|` (in applications, a norm on
$`\Phi`). Then every functional $`\mathcal{l}` on $`\Phi` bounded by $`p` is represented: there is
$`u \in H` with $`E \varphi u = \mathcal{l} \varphi` for every $`\varphi`.

Unlike Lax–Milgram, the theorem gives no uniqueness, and it needs neither continuity of $`E` in
$`\varphi` nor completeness of the test space. This is what makes it applicable to evolution
equations. For $`u' + A(t) u = f` with $`u(0) = u_0` in a Gelfand triple
$`V \hookrightarrow H \hookrightarrow V^*`, one takes $`L^2(0, T; V)` for the Hilbert space and the
$`C^1` functions $`\varphi : \mathbb{R} \to V` with $`\varphi(T) = 0` for the test space, with
$`E(\varphi, u) = \int (A(t) u \varphi - \langle u, \varphi' \rangle)`: integrating by parts,
$`E(\varphi, \varphi) = \frac{1}{2} \|\varphi(0)\|^2 + \int A(t) \varphi \varphi` is coercive for
$`p(\varphi) = (\|\varphi\|^2_{L^2(V)} + \|\varphi(0)\|^2)^{1/2}`, which also bounds the right-hand
side $`\ell(\varphi) = \int f \varphi + \langle u_0, \varphi(0) \rangle`
({name (scope := "TauCeti.Analysis.PDE.Parabolic.Existence")}`TauCeti.exists_memLp_forall_setIntegral_eq_add_inner`).

## The proof

By the Fréchet–Riesz theorem, $`E(\varphi, u) = \langle T \varphi, u \rangle` for a linear map
$`T : \Phi \to H`. Coercivity and Cauchy–Schwarz give
$`c\, p(\varphi)^2 \le \langle T \varphi, j \varphi \rangle \le \|T \varphi\|\, p(\varphi)`, so
$`c p(\varphi) \le \|T \varphi\|`, and therefore $`|\mathcal{l} \varphi| \le (M / c) \|T \varphi\|`.
In particular $`\mathcal{l}` vanishes on the kernel of $`T`, so
$`T \varphi \mapsto \mathcal{l} \varphi` is a well-defined functional on the range of $`T`, of norm
at most $`M / c`. Its Hahn–Banach extension to $`H` is represented, again by Fréchet–Riesz, by the
vector $`u` sought.

## Main declarations

* {forward}`LinearMap.exists_forall_apply_eq_and_norm_le_of_coercive`: Lions' representation
  theorem, with the bound $`\|u\| \le M / c` on the solution.

## References

* J.-L. Lions, _Équations différentielles opérationnelles et problèmes aux limites_,
  Grundlehren *111*, Springer, 1961.
* R. E. Showalter, *Monotone Operators in Banach Space and Nonlinear Partial Differential
  Equations*, Mathematical Surveys and Monographs *49*, AMS, 1997, Chapter III, Section 2.
-/

public section

open scoped InnerProductSpace

namespace LinearMap

variable {Φ H : Type*} [AddCommGroup Φ] [Module ℝ Φ] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [CompleteSpace H]

/-- *Lions' representation theorem.* Let {lean}`H` be a real Hilbert space, {lean}`Φ` a real vector
space with a map $`j : \Phi \to H` and a function $`p : \Phi \to \mathbb{R}` dominating it,
$`\|j \varphi\| \le p \varphi`, and let {lean}`E` assign to each $`\varphi \in \Phi` a continuous
linear functional on {lean}`H` that is coercive on the diagonal,
$`c p(\varphi)^2 \le E \varphi (j \varphi)` with $`c > 0`. Then every linear functional {lean}`ℓ` on
{lean}`Φ` with $`|\mathcal{l} \varphi| \le M p(\varphi)` is represented by some $`u \in H`, in the
sense that $`E \varphi u = \mathcal{l} \varphi` for every $`\varphi \in \Phi`, and $`u` can be
chosen with $`\|u\| \le M / c`.

No continuity of {lean}`E` in $`\varphi`, completeness of {lean}`Φ` or uniqueness of $`u` is
claimed; the test space {lean}`Φ` carries no topology at all. -/
theorem exists_forall_apply_eq_and_norm_le_of_coercive (E : Φ →ₗ[ℝ] StrongDual ℝ H) (j : Φ → H)
    (p : Φ → ℝ) (ℓ : Φ →ₗ[ℝ] ℝ) {c M : ℝ} (hc : 0 < c) (hM : 0 ≤ M)
    (hE : ∀ φ, c * p φ ^ 2 ≤ E φ (j φ)) (hj : ∀ φ, ‖j φ‖ ≤ p φ)
    (hℓ : ∀ φ, |ℓ φ| ≤ M * p φ) :
    ∃ u : H, (∀ φ, E φ u = ℓ φ) ∧ ‖u‖ ≤ M / c := by
  -- The Fréchet–Riesz representatives of the functionals `E φ`.
  let T : Φ →ₗ[ℝ] H :=
    { toFun := fun φ => (InnerProductSpace.toDual ℝ H).symm (E φ)
      map_add' := fun φ ψ => by simp
      map_smul' := fun r φ => by simp }
  have hT : ∀ φ x, ⟪T φ, x⟫_ℝ = E φ x := fun φ x => InnerProductSpace.toDual_symm_apply
  -- Coercivity and Cauchy–Schwarz bound `ℓ` by the norm of `T`.
  have hbound : ∀ φ, |ℓ φ| ≤ M / c * ‖T φ‖ := by
    intro φ
    have hpT : c * p φ ^ 2 ≤ ‖T φ‖ * p φ :=
      calc c * p φ ^ 2 ≤ ⟪T φ, j φ⟫_ℝ := (hE φ).trans_eq (hT φ (j φ)).symm
        _ ≤ ‖T φ‖ * ‖j φ‖ := real_inner_le_norm _ _
        _ ≤ ‖T φ‖ * p φ := by gcongr; exact hj φ
    have hcp : c * p φ ≤ ‖T φ‖ := by nlinarith [norm_nonneg (T φ)]
    rw [div_mul_eq_mul_div, le_div_iff₀ hc]
    nlinarith [hℓ φ]
  -- Hence `T φ ↦ ℓ φ` is a well-defined bounded functional on the range of `T`.
  have hker : ker T ≤ ker ℓ := fun φ hφ =>
    mem_ker.mpr <| by simpa [mem_ker.mp hφ] using hbound φ
  let g₀ : range T →ₗ[ℝ] ℝ := ((ker T).liftQ ℓ hker).comp T.quotKerEquivRange.symm.toLinearMap
  have hg₀ : ∀ φ, g₀ ⟨T φ, mem_range_self T φ⟩ = ℓ φ := fun φ => by simp [g₀]
  let g : StrongDual ℝ (range T) := g₀.mkContinuous (M / c) fun y => by
    obtain ⟨_, φ, rfl⟩ := y
    rw [hg₀ φ, Real.norm_eq_abs, ← Submodule.norm_coe]
    exact hbound φ
  -- Its Hahn–Banach extension is represented by the solution.
  obtain ⟨G, hG, hGn⟩ := exists_extension_norm_eq (range T) g
  refine ⟨(InnerProductSpace.toDual ℝ H).symm G, fun φ => ?_, ?_⟩
  · rw [← hT, real_inner_comm, InnerProductSpace.toDual_symm_apply]
    simpa [g, hg₀] using hG ⟨T φ, mem_range_self T φ⟩
  · rw [LinearIsometryEquiv.norm_map, hGn]
    exact mkContinuous_norm_le _ (by positivity) _

end LinearMap
