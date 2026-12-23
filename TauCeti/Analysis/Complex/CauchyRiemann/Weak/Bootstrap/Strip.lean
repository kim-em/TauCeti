/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.CauchyRiemann.Weak
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import TauCeti.Analysis.Complex.CauchyRiemann.Weak.Bootstrap.Boundary
import TauCeti.Analysis.Complex.CauchyRiemann.Weak.Invariance
import scripts.DocRoles

set_option doc.verso true

/-!
# Elliptic bootstrapping on a strip with totally real boundary conditions on both edges

Let $`\Omega \subseteq \mathbb{C}` be open, write $`z = s + i t` and
$`S = \Omega \cap \{0 \le t \le 1\}`, the part of $`\Omega` in the closed strip
$`\mathbb{R} \times [0, 1]`, and let $`V` be a finite-dimensional real inner product space with two
isometric involutions $`R_0` and $`R_1`, whose fixed spaces play the role of the totally real
boundary conditions on the two edges $`t = 0` and $`t = 1`. Let $`u` be a weak solution on $`S` of
the nonlinear Cauchy–Riemann equation

$`\partial_s u + J(z, u)\, \partial_t u = \eta(z, u)`

in the sense of {name}`TauCeti.IsWeakCauchyRiemannOn` (applied to $`p`, $`S`, $`J`, $`\eta` and
$`u`), for $`p > 2`, with $`J(z, u z)^2 = -1`, the boundary conditions
$`u(s) \in \operatorname{Fix} R_0` and $`u(s + i) \in \operatorname{Fix} R_1` for real $`s`,
and $`J` anticommuting with $`R_0` along the lower edge and with $`R_1` along the upper edge.
If $`J` and $`\eta` are of class $`C^{\mathcal{l}}` up to the edges near the graph of $`u`,
then $`u` is of class $`C^{\mathcal{l}}` on $`S`, including at the points of both edges
({forward}`TauCeti.contDiffOn_of_isWeakCauchyRiemannOn_strip`). This is the form
of elliptic regularity used for holomorphic strips with boundary on two Lagrangians, as in Floer's
strips.

The lower edge is the half-plane theorem
{name}`TauCeti.contDiffOn_of_isWeakCauchyRiemannOn_halfPlane` applied on $`\Omega \cap \{t < 1\}`.
The upper edge is reduced to the lower one by the rotation $`\rho(z) = i - z` by the angle $`\pi`,
which exchanges the two edges and preserves the orientation of the strip: $`u \circ \rho` is a weak
solution of the equation with the field $`J \circ \rho` and the term $`-\eta \circ \rho`
({name}`TauCeti.IsWeakCauchyRiemannOn.comp_real_mul_add`), whose lower edge is the upper edge of
$`u`.

## References

* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, second edition,
  Appendix B.4 (Theorem B.4.1 and Remark B.4.3).
-/

public section

open MeasureTheory TopologicalSpace Complex Set
open scoped ENNReal ContDiff

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {Ω : Opens ℂ} {W : Set (ℂ × V)} {J : ℂ → V → V →L[ℝ] V} {η : ℂ → V → V} {u : ℂ → V}
  {R₀ R₁ : V ≃ₗᵢ[ℝ] V} {p : ℝ≥0∞}

/-- The lower edge: the half-plane theorem
{name}`TauCeti.contDiffOn_of_isWeakCauchyRiemannOn_halfPlane` on $`\Omega \cap \{t < 1\}` gives the
regularity on $`\Omega \cap \{0 \le t < 1\}`. -/
private theorem contDiffOn_of_isWeakCauchyRiemannOn_strip_Ico (hp : 2 < p) {ℓ : ℕ∞}
    (hW : IsOpen W)
    (hJ : ContDiffOn ℝ ℓ (fun x : ℂ × V => J x.1 x.2) (W ∩ {x | x.1.im ∈ Icc 0 1}))
    (hη : ContDiffOn ℝ ℓ (fun x : ℂ × V => η x.1 x.2) (W ∩ {x | x.1.im ∈ Icc 0 1}))
    (huW : ∀ z ∈ (Ω : Set ℂ) ∩ im ⁻¹' Icc 0 1, (z, u z) ∈ W)
    (hJ2 : ∀ᵐ z ∂volume.restrict ((Ω : Set ℂ) ∩ im ⁻¹' Icc 0 1), J z (u z) * J z (u z) = -1)
    (hR₀ : Function.Involutive R₀) (huR₀ : ∀ s : ℝ, (s : ℂ) ∈ Ω → R₀ (u s) = u s)
    (hJR₀ : ∀ s : ℝ, (s : ℂ) ∈ Ω → ∀ v, R₀ (J s (u s) v) = -J s (u s) (R₀ v))
    (h : IsWeakCauchyRiemannOn p ((Ω : Set ℂ) ∩ im ⁻¹' Icc 0 1) J η u) :
    ContDiffOn ℝ ℓ u ((Ω : Set ℂ) ∩ im ⁻¹' Ico 0 1) := by
  have hlt : IsOpen {z : ℂ | z.im < 1} := isOpen_lt continuous_im continuous_const
  set Ω₀ : Opens ℂ := Ω ⊓ ⟨_, hlt⟩
  have hΩ₀ : (Ω₀ : Set ℂ) ∩ {z | 0 ≤ z.im} = (Ω : Set ℂ) ∩ im ⁻¹' Ico 0 1 := by
    ext z
    simp [Ω₀, and_assoc, and_comm (a := z.im < 1)]
  have hS₀ : (Ω₀ : Set ℂ) ∩ {z | 0 ≤ z.im} ⊆ (Ω : Set ℂ) ∩ im ⁻¹' Icc 0 1 :=
    fun z hz => ⟨hz.1.1, hz.2, hz.1.2.le⟩
  rw [← hΩ₀]
  exact contDiffOn_of_isWeakCauchyRiemannOn_halfPlane hp
    (hW.inter (isOpen_lt (continuous_im.comp continuous_fst) continuous_const))
    (hJ.mono fun x hx => ⟨hx.1.1, hx.2, hx.1.2.le⟩) (hη.mono fun x hx => ⟨hx.1.1, hx.2, hx.1.2.le⟩)
    (fun z hz => ⟨huW z (hS₀ hz), hz.1.2⟩) (ae_restrict_of_ae_restrict_of_subset hS₀ hJ2) hR₀
    (fun s hs => huR₀ s hs.1) (fun s hs => hJR₀ s hs.1) (h.mono hS₀)

/-- *Regularity of weak solutions on a strip with totally real boundary conditions.* Let
$`2 < p \le \infty` and $`\mathcal{l} \le \infty`, and let {lean}`R₀` and {lean}`R₁` be isometric
involutions of {lean}`V`. Let {lean}`J` and {lean}`η` be of class $`C^{\mathcal{l}}` jointly in
$`(z, x)` on $`W \cap \{0 \le \operatorname{Im} z \le 1\}`, for an open set {lean}`W` containing the
graph of {lean}`u` over $`S = \Omega \cap \{0 \le \operatorname{Im} z \le 1\}`, with
$`J(z, u z)^2 = -1` for almost every $`z \in S`. Suppose that, for real $`s`, $`u(s)` is fixed by
{lean}`R₀` and $`J(s, u(s))` anticommutes with {lean}`R₀` when $`s \in \Omega`, and $`u(s + i)` is
fixed by {lean}`R₁` and $`J(s + i, u(s + i))` anticommutes with {lean}`R₁` when $`s + i \in \Omega`.
A weak solution {lean}`u` on $`S` of $`\partial_s u + J(z, u)\, \partial_t u = \eta(z, u)` is then
of class $`C^{\mathcal{l}}` on $`S`, including at the points of both edges. -/
theorem contDiffOn_of_isWeakCauchyRiemannOn_strip (hp : 2 < p) {ℓ : ℕ∞} (hW : IsOpen W)
    (hJ : ContDiffOn ℝ ℓ (fun x : ℂ × V => J x.1 x.2) (W ∩ {x | x.1.im ∈ Icc 0 1}))
    (hη : ContDiffOn ℝ ℓ (fun x : ℂ × V => η x.1 x.2) (W ∩ {x | x.1.im ∈ Icc 0 1}))
    (huW : ∀ z ∈ (Ω : Set ℂ) ∩ im ⁻¹' Icc 0 1, (z, u z) ∈ W)
    (hJ2 : ∀ᵐ z ∂volume.restrict ((Ω : Set ℂ) ∩ im ⁻¹' Icc 0 1), J z (u z) * J z (u z) = -1)
    (hR₀ : Function.Involutive R₀) (huR₀ : ∀ s : ℝ, (s : ℂ) ∈ Ω → R₀ (u s) = u s)
    (hJR₀ : ∀ s : ℝ, (s : ℂ) ∈ Ω → ∀ v, R₀ (J s (u s) v) = -J s (u s) (R₀ v))
    (hR₁ : Function.Involutive R₁)
    (huR₁ : ∀ s : ℝ, (s + I : ℂ) ∈ Ω → R₁ (u (s + I)) = u (s + I))
    (hJR₁ : ∀ s : ℝ, (s + I : ℂ) ∈ Ω → ∀ v,
      R₁ (J (s + I) (u (s + I)) v) = -J (s + I) (u (s + I)) (R₁ v))
    (h : IsWeakCauchyRiemannOn p ((Ω : Set ℂ) ∩ im ⁻¹' Icc 0 1) J η u) :
    ContDiffOn ℝ ℓ u ((Ω : Set ℂ) ∩ im ⁻¹' Icc 0 1) := by
  set S : Set ℂ := (Ω : Set ℂ) ∩ im ⁻¹' Icc 0 1
  have hSm : MeasurableSet S :=
    Ω.isOpen.measurableSet.inter (measurableSet_Icc.preimage measurable_im)
  -- The rotation `ρ z = i - z` by the angle `π` exchanges the two edges of the strip.
  set ρ : ℂ → ℂ := fun z => I - z
  have hρ (z : ℂ) : ((-1 : ℝ) : ℂ) * z + I = ρ z := by push_cast [ρ]; ring
  have hρim (z : ℂ) : (ρ z).im = 1 - z.im := by simp [ρ]
  have hρc {n : WithTop ℕ∞} : ContDiff ℝ n ρ := by fun_prop
  have hSρ : ρ ⁻¹' S = ((⟨ρ ⁻¹' Ω, Ω.isOpen.preimage (hρc (n := 0)).continuous⟩ : Opens ℂ) :
      Set ℂ) ∩ im ⁻¹' Icc 0 1 := by
    ext z
    simp only [S, mem_preimage, mem_inter_iff, SetLike.mem_coe, Opens.mem_mk, mem_Icc, hρim]
    constructor <;> rintro ⟨h₁, h₂, h₃⟩ <;> exact ⟨h₁, by linarith, by linarith⟩
  have hs (s : ℝ) : ρ s = ((-s : ℝ) : ℂ) + I := by push_cast [ρ]; ring
  set m : ℂ × V → ℂ × V := fun x => (ρ x.1, x.2)
  have hm {n : WithTop ℕ∞} : ContDiff ℝ n m := (hρc.comp contDiff_fst).prodMk contDiff_snd
  have hmW : MapsTo m (m ⁻¹' W ∩ {x | x.1.im ∈ Icc 0 1}) (W ∩ {x | x.1.im ∈ Icc 0 1}) :=
    fun x hx => ⟨hx.1, by
      have := hx.2.out
      simp only [m, mem_ofPred_eq, hρim, mem_Icc] at this ⊢
      constructor <;> linarith⟩
  -- The lower edge of the weak solution `u ∘ ρ` is the upper edge of `u`.
  have hρw : IsWeakCauchyRiemannOn p (ρ ⁻¹' S) (fun z => J (ρ z))
      (fun z x => (-1 : ℝ) • η (ρ z) x) (fun z => u (ρ z)) := by
    simpa only [hρ] using h.comp_real_mul_add (c := -1) (by norm_num) I
      (fun z hz => by simpa only [hρ] using mem_preimage.1 hz)
  have hup := contDiffOn_of_isWeakCauchyRiemannOn_strip_Ico (W := m ⁻¹' W)
    (J := fun z => J (ρ z)) (η := fun z x => (-1 : ℝ) • η (ρ z) x) (u := fun z => u (ρ z))
    (R₀ := R₁) hp (hW.preimage (hm (n := 0)).continuous) (hJ.comp hm.contDiffOn hmW)
    ((hη.comp hm.contDiffOn hmW).const_smul (-1 : ℝ))
    (fun z hz => huW _ (by rw [← hSρ] at hz; exact hz))
    (hSρ ▸ ((Measure.measurePreserving_sub_left volume I).restrict_preimage
      hSm).quasiMeasurePreserving.ae hJ2) hR₁
    (fun s hs' => by simpa only [hs] using huR₁ (-s) (hs s ▸ hs'))
    (fun s hs' => by simpa only [hs] using hJR₁ (-s) (hs s ▸ hs'))
    (hSρ ▸ hρw)
  -- Glue the two pieces along the open sets `{t < 1}` and `{0 < t}`.
  refine contDiffOn_of_locally_contDiffOn fun z hz => ?_
  rcases lt_or_eq_of_le hz.2.2 with h1 | h1
  · refine ⟨{w | w.im < 1}, isOpen_lt continuous_im continuous_const, h1, ?_⟩
    exact (contDiffOn_of_isWeakCauchyRiemannOn_strip_Ico hp hW hJ hη huW hJ2 hR₀ huR₀ hJR₀
      h).mono fun w hw => ⟨hw.1.1, hw.1.2.1, hw.2⟩
  · refine ⟨{w | 0 < w.im}, isOpen_lt continuous_const continuous_im, by simp [h1], ?_⟩
    refine (hup.comp hρc.contDiffOn ?_).congr fun w _ => by simp [ρ]
    rintro w ⟨⟨hwΩ, -, hw1⟩, hwpos⟩
    have hw : 0 < w.im := hwpos
    refine ⟨by simpa [ρ] using hwΩ, ?_⟩
    simp only [mem_preimage, hρim, mem_Ico]
    constructor <;> linarith

end TauCeti
