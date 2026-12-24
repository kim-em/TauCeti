/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Cayley.Path
public import TauCeti.Geometry.Symplectic.Manifold.Suspension.Seam.Extension
import TauCeti.Topology.Algebra.Module.FiniteDimension
import scripts.DocRoles

set_option doc.verso true

/-!
# Seam-compatible vertical families and compatible structures on a symplectic suspension

Let $`\varphi` be a symplectomorphism of a finite-dimensional manifold $`M` with symplectic form
$`\sigma`, let $`Y_{\varphi} = (\mathbb{R} \times M) / ((t, x) \sim (t + 1, \varphi^{-1} x))` be its
mapping torus and let $`X_{\varphi} = (\mathbb{R} / \mathbb{Z})_s \times Y_{\varphi}` carry the form
$`\Omega = ds \land dt + \sigma_v`. A block almost complex structure on $`X_{\varphi}` descends from
a vertical family $`K_{(s,t),x}` of almost complex structures on $`T_x M` which is periodic in $`s`
and satisfies the seam identity $`K_{t + 1} = \varphi^* K_t`
({name}`TauCeti.SmoothMappingTorus.suspensionAlmostComplexStructure`). This file constructs such a
family from a single $`\sigma`-compatible almost complex structure $`J_0` on $`M`; no
$`\varphi`-invariant structure is needed.

Write $`J_k = (\varphi^k)^* J_0` for $`k \in \mathbb{Z}`
({forward}`TauCeti.SmoothMappingTorus.seamStructure`), which are all $`\sigma`-compatible, and
$`J_{k + 1} = \varphi^* J_k`. The _Cayley collar path_ from $`J_0` to $`J_1 = \varphi^* J_0` is the
smooth Cayley path between them, reparametrized to be constant for $`t \le 1/3` and for $`t \ge 2/3`
({forward}`TauCeti.SmoothMappingTorus.seamPath`). The family is the vertical family of its seam
extension $`t \mapsto (\varphi^{\lfloor t \rfloor})^* \gamma(t - \lfloor t \rfloor)`
({name}`TauCeti.SmoothMappingTorus.seamExtensionFamily`), so that

$`K_{(s,t),x} = (\varphi^{\lfloor t \rfloor})^* \operatorname{cayleyPath}(J_0, J_1, 3(t - \lfloor t \rfloor) - 1)`
at $`x`

({forward}`TauCeti.SmoothMappingTorus.seamFamily`). The seam extension of a collar-constant path is
jointly smooth and satisfies the seam identity, and by naturality of the Cayley path under pullback,
on the slab $`k - 1/3 \le t \le k + 4/3` the family is the Cayley path from $`J_k` to $`J_{k + 1}`
({forward}`TauCeti.SmoothMappingTorus.seamExtension_seamPath_of_mem_Icc`). The family is
$`\sigma`-compatible everywhere and equals $`J_0` for $`|t| \le 1/3`.

The descended structure {forward}`TauCeti.SmoothMappingTorus.seamAlmostComplexStructure` on
$`X_{\varphi}` is therefore smooth and compatible with $`\Omega`, sends $`\partial_s` to the
suspension vector field $`T = \partial_t`, and restricts to $`J_0` on the vertical tangent spaces of
the fibres over times $`t` with $`|t| \le 1/3`.

The construction depends smoothly on $`J_0`. Let $`K_0 p` be a family of $`\sigma`-compatible
structures on $`M` depending smoothly on a parameter $`p` in a manifold $`P`, in the sense that
$`(p, x) \mapsto K_0 p x` is a smooth section of the tangent endomorphism bundle along
$`P \times M \to M`. Then the vertical families built from the $`K_0 p` are jointly smooth in
$`(p, ((s, t), x))` ({forward}`TauCeti.SmoothMappingTorus.contMDiff_seamFamily_family`), and the
descended structures on $`X_{\varphi}` are jointly smooth in $`(p, y)`
({forward}`TauCeti.SmoothMappingTorus.contMDiff_seamAlmostComplexStructure_family`). For each $`p`
the descended structure is the structure built from $`K_0 p` alone, so it is compatible with
$`\Omega`, has block form and restricts to $`K_0 p` near time zero. Neither compactness nor finite
dimension of $`P` is needed. The endpoint $`\varphi^* K_0 p` of each path is the pullback of the
given family; no separate endpoint family is chosen.

The symplectomorphism may vary with the parameter as well. For a family $`\Phi p` of
symplectomorphisms of $`(M, \sigma)` the vertical families of $`\Phi p` built from $`K_0 p` live on
the same space $`(\mathbb{R} \times \mathbb{R}) \times M`, while their descents live on the
different mapping tori of the $`\Phi p`. On the slab $`k - 1/3 < t < k + 4/3` the vertical family
only involves the two structures $`((\Phi p)^k)^* K_0 p` and $`((\Phi p)^{k + 1})^* K_0 p`, so it is
jointly smooth there as soon as these two families are
({forward}`TauCeti.SmoothMappingTorus.contMDiffOn_seamFamily_family`). For $`k = 0` they are
$`K_0 p` and the endpoint family $`(\Phi p)^* K_0 p`, so smoothness on this slab needs no smooth
dependence of $`\Phi p` on $`p`. For each fixed $`p` the seam identity determines the family at all
other times from this slab, but joint smoothness at all times requires every pullback
$`((\Phi p)^k)^* K_0 p` to be jointly smooth
({forward}`TauCeti.SmoothMappingTorus.contMDiff_seamFamily_family_of_contMDiff_seamStructure`). If
$`\Phi p x` and $`(\Phi p)^{-1} x` are jointly smooth in $`(p, x)`, then so are all the powers
$`\Phi p^k`, the pullbacks $`((\Phi p)^k)^* K_0 p` are jointly smooth, and the vertical families are
jointly smooth for all times
({forward}`TauCeti.SmoothMappingTorus.contMDiff_seamFamily_family_of_contMDiff`).

## Main definitions

* {forward}`TauCeti.SmoothMappingTorus.seamStructure` applied to hσ, hJ₀ and $`k`: the structure
  $`(\varphi^k)^* J_0`.
* {forward}`TauCeti.SmoothMappingTorus.seamPath` applied to hσ and hJ₀: the Cayley collar path from
  $`J_0` to $`\varphi^* J_0`.
* {forward}`TauCeti.SmoothMappingTorus.seamFamily` applied to hσ and hJ₀: the vertical family $`K`.
* {forward}`TauCeti.SmoothMappingTorus.seamAlmostComplexStructure` applied to hσ and hJ₀: the
  descended block structure on $`(\mathbb{R} / \mathbb{Z}) \times Y_{\varphi}`.

## Main results

* {forward}`TauCeti.SmoothMappingTorus.contMDiff_seamFamily`: the vertical family is jointly smooth.
* {forward}`TauCeti.SmoothMappingTorus.mfderiv_symm_seamFamily`: the seam identity.
* {forward}`TauCeti.SmoothMappingTorus.compatible_seamFamily`: the family is $`\sigma`-compatible.
* {forward}`TauCeti.SmoothMappingTorus.seamExtension_seamPath_of_mem_Icc`,
  {forward}`TauCeti.SmoothMappingTorus.pullback_zpow_seamPath`: on the slab
  $`k - 1/3 \le t \le k + 4/3` the vertical family is the single Cayley path from $`J_k` to
  $`J_{k + 1}`.
* {forward}`TauCeti.SmoothMappingTorus.seamFamily_of_mem_Icc`,
  {forward}`TauCeti.SmoothMappingTorus.seamFamily_eq_of_mem_Icc`: the family is $`J_k` on the collar
  of width $`1/3` around the integer time $`k`, and $`J_0` around time $`0`.
* {forward}`TauCeti.SmoothMappingTorus.seamAlmostComplexStructure_def`: the descended structure is
  {name}`TauCeti.SmoothMappingTorus.suspensionAlmostComplexStructure` of the seam family.
* {forward}`TauCeti.SmoothMappingTorus.compatible_seamAlmostComplexStructure`: the descended
  structure is compatible with $`\Omega`.
* {forward}`TauCeti.SmoothMappingTorus.seamAlmostComplexStructure_mk`: in the coordinates
  $`(s, t, x)` with $`|t| \le 1/3`, it sends $`a \partial_s + b \partial_t + v` to
  $`-b \partial_s + a \partial_t + J_0 v`.
* {forward}`TauCeti.SmoothMappingTorus.contMDiff_seamFamily_family`,
  {forward}`TauCeti.SmoothMappingTorus.contMDiff_seamAlmostComplexStructure_family`: for a smooth
  family of compatible structures $`K_0 p`, the vertical families and the descended structures
  depend smoothly on the parameter $`p`.
* {forward}`TauCeti.SmoothMappingTorus.contMDiffOn_seamFamily_family`: for a family of
  symplectomorphisms $`\Phi p`, the vertical families are jointly smooth on the slab
  $`k - 1/3 < t < k + 4/3` when the structures $`((\Phi p)^k)^* K_0 p` and
  $`((\Phi p)^{k + 1})^* K_0 p` are.
* {forward}`TauCeti.SmoothMappingTorus.contMDiff_seamFamily_family_of_contMDiff_seamStructure`,
  {forward}`TauCeti.SmoothMappingTorus.contMDiff_seamFamily_family_of_contMDiff`: they are jointly
  smooth everywhere when all the structures $`((\Phi p)^k)^* K_0 p` are, in particular when
  $`\Phi p` and its inverse depend smoothly on $`p`.
* {forward}`TauCeti.SmoothMappingTorus.seamStructure_pullback`,
  {forward}`TauCeti.SmoothMappingTorus.seamPath_eq_pullback`,
  {forward}`TauCeti.SmoothMappingTorus.mfderiv_seamFamily_of_semiconj`: for a diffeomorphism $`e`
  conjugating $`\varphi` to $`\psi`, the construction from $`e^* J_0'` for $`\varphi` is the
  pullback along $`e` of the construction from $`J_0'` for $`\psi`, so $`de` intertwines the two
  vertical families.

## References

* Michael Hutchings and Michael Sullivan, _The periodic Floer homology of a Dehn twist_, Algebraic
  & Geometric Topology 5 (2005), 301–354, Section 2 (admissible almost complex structures on
  $`\mathbb{R} \times Y_{\varphi}`).
* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, second edition, Section
  2.2 (the action $`J \mapsto \varphi^* J` of symplectomorphisms on compatible almost complex
  structures).
-/

public noncomputable section

open Bundle Function Set
open scoped Manifold ContDiff Topology

namespace TauCeti.SmoothMappingTorus

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {φ : M ≃ₘ⟮I, I⟯ M} {σ : SmoothTwoForm I M} (hσ : SmoothForm.mpullback φ φ.contMDiff σ = σ)
  {J₀ : SmoothAlmostComplexStructure I M} (hJ₀ : σ.Compatible J₀)

/-! ### The structures $`(\varphi^k)^* J_0` -/

variable (φ J₀) in
/-- The pullback $`(\varphi^k)^* J_0` of {lean}`J₀` by the {lean}`k`-th power of the
symplectomorphism {lean}`φ`. -/
def seamStructure (k : ℤ) : SmoothAlmostComplexStructure I M :=
  J₀.pullback (φ ^ k)

include hσ hJ₀ in
/-- Every structure $`(\varphi^k)^* J_0` is compatible with {lean}`σ`. -/
theorem compatible_seamStructure (k : ℤ) :
    σ.Compatible (seamStructure φ J₀ k) := by
  have h := hJ₀.pullback (φ ^ k)
  rwa [SmoothForm.mpullback_zpow_eq_self hσ k] at h

/-- The structure $`(\varphi^0)^* J_0` is {lean}`J₀`. -/
@[simp]
theorem seamStructure_zero : seamStructure φ J₀ 0 = J₀ := by
  rw [seamStructure, zpow_zero, Diffeomorph.one_def,
    SmoothAlmostComplexStructure.pullback_refl]

/-- Consecutive structures differ by a pullback along {lean}`φ`: $`J_{k + 1} = \varphi^* J_k`. -/
theorem seamStructure_add_one (k : ℤ) :
    seamStructure φ J₀ (k + 1) =
      (seamStructure φ J₀ k).pullback φ := by
  rw [seamStructure, seamStructure, zpow_add_one, Diffeomorph.mul_def,
    SmoothAlmostComplexStructure.pullback_trans]

/-- The structure $`(\varphi^1)^* J_0` is the pullback $`\varphi^* J_0`, the endpoint of the first
piece of the vertical family. -/
@[simp]
theorem seamStructure_one : seamStructure φ J₀ 1 = J₀.pullback φ := by
  rw [seamStructure, zpow_one]

/-- Pulling $`J_j = (\varphi^j)^* J_0` back by $`\varphi^k` gives $`J_{j + k}`. -/
theorem pullback_zpow_seamStructure (j k : ℤ) :
    (seamStructure φ J₀ j).pullback (φ ^ k) = seamStructure φ J₀ (j + k) := by
  rw [seamStructure, seamStructure, ← SmoothAlmostComplexStructure.pullback_mul, ← zpow_add]

/-! ### The Cayley collar path -/

/-- The Cayley collar path from {lean}`J₀` to $`\varphi^* J_0`: the smooth Cayley path between them,
reparametrized to be constant for $`t \le 1/3` and for $`t \ge 2/3`. -/
def seamPath (t : ℝ) : SmoothAlmostComplexStructure I M :=
  (compatible_seamStructure hσ hJ₀ 0).cayleyPath (compatible_seamStructure hσ hJ₀ 1).tames
    (3 * t - 1)

/-- On the collar $`t \le 1/3` the Cayley collar path is {lean}`J₀`. -/
theorem seamPath_of_le {t : ℝ} (ht : t ≤ 1 / 3) : seamPath hσ hJ₀ t = J₀ := by
  rw [seamPath, SmoothTwoForm.Compatible.cayleyPath_of_nonpos _ _ (by linarith),
    seamStructure_zero]

/-- On the collar $`t \ge 2/3` the Cayley collar path is $`\varphi^* J_0`. -/
theorem seamPath_of_ge {t : ℝ} (ht : 2 / 3 ≤ t) : seamPath hσ hJ₀ t = J₀.pullback φ := by
  rw [seamPath, SmoothTwoForm.Compatible.cayleyPath_of_one_le _ _ (by linarith),
    seamStructure_one]

/-- Every structure of the Cayley collar path is compatible with {lean}`σ`. -/
theorem compatible_seamPath (t : ℝ) : σ.Compatible (seamPath hσ hJ₀ t) :=
  (compatible_seamStructure hσ hJ₀ 0).compatible_cayleyPath (compatible_seamStructure hσ hJ₀ 1) _

/-- Pulling the Cayley collar path back by $`\varphi^k` gives the Cayley path from $`J_k` to
$`J_{k + 1}`. -/
theorem pullback_zpow_seamPath (k : ℤ) (t : ℝ) :
    (seamPath hσ hJ₀ t).pullback (φ ^ k) =
      (compatible_seamStructure hσ hJ₀ k).cayleyPath
        (compatible_seamStructure hσ hJ₀ (k + 1)).tames (3 * t - 1) := by
  rw [seamPath, SmoothTwoForm.Compatible.pullback_cayleyPath]
  exact SmoothTwoForm.Compatible.cayleyPath_congr _ _ _ _
    (by rw [pullback_zpow_seamStructure, zero_add])
    (by rw [pullback_zpow_seamStructure, add_comm]) _

/-- On the slab $`k - 1/3 \le t \le k + 4/3`, the seam extension of the Cayley collar path is the
pullback by $`\varphi^k` of the path at time $`t - k`: the neighbouring pieces agree with it on the
collars. -/
theorem seamExtension_seamPath_of_mem_Icc {k : ℤ} {t : ℝ}
    (ht : t ∈ Icc ((k : ℝ) - 1 / 3) (k + 4 / 3)) :
    seamExtension φ (seamPath hσ hJ₀) t = (seamPath hσ hJ₀ (t - k)).pullback (φ ^ k) := by
  have h0 : seamPath hσ hJ₀ 0 = J₀ := seamPath_of_le hσ hJ₀ (by norm_num)
  rcases lt_or_ge t k with hk | hk
  · exact seamExtension_eq_pullback_of_mem_Ico_sub_one ⟨by linarith [ht.1], hk⟩
      (by rw [h0, seamPath_of_le hσ hJ₀ (by linarith)])
      (by rw [h0, seamPath_of_ge hσ hJ₀ (by linarith [ht.1])])
  rcases lt_or_ge t (k + 1) with hk' | hk'
  · exact seamExtension_of_mem_Ico_intCast ⟨hk, hk'⟩
  · exact seamExtension_eq_pullback_of_mem_Ico_add_one ⟨hk', by linarith [ht.2]⟩
      (by rw [h0, seamPath_of_le hσ hJ₀ (by linarith [ht.2])])
      (by rw [h0, seamPath_of_ge hσ hJ₀ (by linarith)])

/-! ### The vertical family -/

/-- The seam-compatible vertical family on $`(\mathbb{R} \times \mathbb{R}) \times M`: the vertical
family of the seam extension of the Cayley collar path from {lean}`J₀` to $`\varphi^* J_0`. -/
def seamFamily (p : (ℝ × ℝ) × M) : AlmostComplexStructure (TangentSpace I p.2) :=
  seamExtensionFamily φ (seamPath hσ hJ₀) p

/-- The seam family is the vertical family of the seam extension of the Cayley collar path. -/
theorem seamFamily_eq_seamExtensionFamily :
    seamFamily hσ hJ₀ = seamExtensionFamily φ (seamPath hσ hJ₀) := (rfl)

/-- The vertical family applied to a tangent vector. -/
theorem seamFamily_apply (p : (ℝ × ℝ) × M) (v : TangentSpace I p.2) :
    seamFamily hσ hJ₀ p v = seamExtension φ (seamPath hσ hJ₀) p.1.2 p.2 v :=
  seamExtensionFamily_apply p v

section Family

variable {EP HP P : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP] [TopologicalSpace HP]
  {IP : ModelWithCorners ℝ EP HP} [TopologicalSpace P] [ChartedSpace HP P]
  {Φ : P → M ≃ₘ⟮I, I⟯ M} (hΦ : ∀ p, SmoothForm.mpullback (Φ p) (Φ p).contMDiff σ = σ)
  {K₀ : P → SmoothAlmostComplexStructure I M} (hK₀ : ∀ p, σ.Compatible (K₀ p))

/-- Let $`\Phi p` be a family of symplectomorphisms and $`K_0 p` a family of compatible structures,
depending on a parameter $`p` in a manifold {lean}`P`. If the structures $`((\Phi p)^k)^* K_0 p` and
$`((\Phi p)^{k + 1})^* K_0 p` are jointly smooth in $`(p, x)`, then the seam-compatible vertical
families of $`\Phi p` built from the $`K_0 p` are jointly smooth in $`(p, ((s, t), x))` on the slab
$`k - 1/3 < t < k + 4/3`. For $`k = 0` these are the families $`K_0 p` and of endpoints
$`(\Phi p)^* K_0 p`; no smooth dependence of $`\Phi p` on $`p` is assumed. -/
theorem contMDiffOn_seamFamily_family (k : ℤ)
    (hk : ContMDiff (IP.prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun q : P × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) q.2
        ((seamStructure (Φ q.1) (K₀ q.1) k).toEndomorphism q.2)))
    (hk₁ : ContMDiff (IP.prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun q : P × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) q.2
        ((seamStructure (Φ q.1) (K₀ q.1) (k + 1)).toEndomorphism q.2))) :
    ContMDiffOn (IP.prod (𝓘(ℝ, ℝ × ℝ).prod I)) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun q : P × ((ℝ × ℝ) × M) ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) q.2.2
        (LinearMap.toContinuousLinearMap (seamFamily (hΦ q.1) (hK₀ q.1) q.2).toLinearMap))
      {q | q.2.1.2 ∈ Ioo ((k : ℝ) - 1 / 3) (k + 4 / 3)} := by
  -- On the slab, the family is a single Cayley path between the two given families, with
  -- parameter `(p, (s, t))`, which is jointly smooth.
  have hc : ContMDiff (IP.prod 𝓘(ℝ, ℝ × ℝ)) 𝓘(ℝ) ∞
      (fun r : P × (ℝ × ℝ) ↦ 3 * (r.2.2 - k) - 1) :=
    (ContDiff.contMDiff (by fun_prop : ContDiff ℝ ∞
      (fun r : ℝ × ℝ ↦ 3 * (r.2 - k) - 1))).comp contMDiff_snd
  have hreassoc : ContMDiff ((IP.prod 𝓘(ℝ, ℝ × ℝ)).prod I) (IP.prod I) ∞
      (fun r : (P × (ℝ × ℝ)) × M ↦ (r.1.1, r.2)) :=
    (contMDiff_fst.comp contMDiff_fst).prodMk contMDiff_snd
  have hpath := (SmoothTwoForm.Compatible.contMDiff_cayleyPath_family
    (K₀ := fun r : P × (ℝ × ℝ) ↦ seamStructure (Φ r.1) (K₀ r.1) k)
    (K₁ := fun r : P × (ℝ × ℝ) ↦ seamStructure (Φ r.1) (K₀ r.1) (k + 1))
    (fun r ↦ compatible_seamStructure (hΦ r.1) (hK₀ r.1) k)
    (fun r ↦ (compatible_seamStructure (hΦ r.1) (hK₀ r.1) (k + 1)).tames)
    (hk.comp hreassoc) (hk₁.comp hreassoc) hc).comp
      (((contMDiff_fst.prodMk (contMDiff_fst.comp contMDiff_snd)).prodMk
        (contMDiff_snd.comp contMDiff_snd)) :
        ContMDiff (IP.prod (𝓘(ℝ, ℝ × ℝ).prod I)) ((IP.prod 𝓘(ℝ, ℝ × ℝ)).prod I) ∞
          (fun q : P × ((ℝ × ℝ) × M) ↦ ((q.1, q.2.1), q.2.2)))
  have hopen : IsOpen {q : P × ((ℝ × ℝ) × M) | q.2.1.2 ∈ Ioo ((k : ℝ) - 1 / 3) (k + 4 / 3)} :=
    isOpen_Ioo.preimage (by fun_prop)
  refine fun q₀ hq₀ ↦ ((hpath q₀).congr_of_eventuallyEq ?_).contMDiffWithinAt
  filter_upwards [hopen.mem_nhds hq₀] with q hq
  rw [seamFamily_eq_seamExtensionFamily, toContinuousLinearMap_seamExtensionFamily,
    seamExtension_seamPath_of_mem_Icc (hΦ q.1) (hK₀ q.1) (Ioo_subset_Icc_self hq),
    pullback_zpow_seamPath]
  simp only [Function.comp_apply]

/-- Let $`\Phi p` be a family of symplectomorphisms and $`K_0 p` a family of compatible structures,
depending on a parameter $`p` in a manifold {lean}`P`. If all the structures $`((\Phi p)^k)^* K_0 p`
are jointly smooth in $`(p, x)`, then the seam-compatible vertical families of $`\Phi p` built from
the $`K_0 p` are jointly smooth in $`(p, ((s, t), x))`. -/
theorem contMDiff_seamFamily_family_of_contMDiff_seamStructure
    (hs : ∀ k : ℤ, ContMDiff (IP.prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun q : P × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) q.2
        ((seamStructure (Φ q.1) (K₀ q.1) k).toEndomorphism q.2))) :
    ContMDiff (IP.prod (𝓘(ℝ, ℝ × ℝ).prod I)) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun q : P × ((ℝ × ℝ) × M) ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) q.2.2
        (LinearMap.toContinuousLinearMap (seamFamily (hΦ q.1) (hK₀ q.1) q.2).toLinearMap)) :=
    fun q₀ ↦ by
  -- Every time `t₀` lies in the slab around `⌊t₀⌋`.
  have h₀ := Int.floor_le q₀.2.1.2
  have h₁ := Int.lt_floor_add_one q₀.2.1.2
  have hopen : IsOpen {q : P × ((ℝ × ℝ) × M) |
      q.2.1.2 ∈ Ioo ((⌊q₀.2.1.2⌋ : ℝ) - 1 / 3) (⌊q₀.2.1.2⌋ + 4 / 3)} :=
    isOpen_Ioo.preimage (by fun_prop)
  exact (contMDiffOn_seamFamily_family hΦ hK₀ ⌊q₀.2.1.2⌋ (hs _) (hs _)).contMDiffAt
    (hopen.mem_nhds ⟨by linarith, by linarith⟩)

/-- For a family $`K_0 p` of {lean}`σ`-compatible structures depending smoothly on a parameter $`p`
in a manifold {lean}`P`, the seam-compatible vertical families built from the $`K_0 p` depend
smoothly on $`(p, ((s, t), x))`. -/
theorem contMDiff_seamFamily_family
    (hs : ContMDiff (IP.prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun q : P × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) q.2
        ((K₀ q.1).toEndomorphism q.2))) :
    ContMDiff (IP.prod (𝓘(ℝ, ℝ × ℝ).prod I)) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun q : P × ((ℝ × ℝ) × M) ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) q.2.2
        (LinearMap.toContinuousLinearMap (seamFamily hσ (hK₀ q.1) q.2).toLinearMap)) :=
  -- This is the case of the constant family `Φ p = φ`, for which the structures
  -- `(φ ^ k)^* K₀ p` depend smoothly on `p` when `K₀ p` does.
  contMDiff_seamFamily_family_of_contMDiff_seamStructure (Φ := fun _ ↦ φ) (fun _ ↦ hσ) hK₀
    fun k ↦ SmoothAlmostComplexStructure.contMDiff_pullback_family (φ ^ k) hs

/-- Let $`\Phi p` be a family of symplectomorphisms of $`(M, \sigma)` and $`K_0 p` a family of
compatible structures, depending on a parameter $`p` in a manifold {lean}`P`. If $`\Phi p x`,
$`(\Phi p)^{-1} x` and $`K_0 p x` are jointly smooth in $`(p, x)`, then the seam-compatible vertical
families of $`\Phi p` built from the $`K_0 p` are jointly smooth in $`(p, ((s, t), x))`. -/
theorem contMDiff_seamFamily_family_of_contMDiff [IsManifold IP ∞ P]
    (hΦs : ContMDiff (IP.prod I) I ∞ fun q : P × M ↦ Φ q.1 q.2)
    (hΦs' : ContMDiff (IP.prod I) I ∞ fun q : P × M ↦ (Φ q.1).symm q.2)
    (hs : ContMDiff (IP.prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun q : P × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) q.2
        ((K₀ q.1).toEndomorphism q.2))) :
    ContMDiff (IP.prod (𝓘(ℝ, ℝ × ℝ).prod I)) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun q : P × ((ℝ × ℝ) × M) ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) q.2.2
        (LinearMap.toContinuousLinearMap (seamFamily (hΦ q.1) (hK₀ q.1) q.2).toLinearMap)) := by
  -- The powers `Φ p ^ k` and their inverses `Φ p ^ (-k)` are jointly smooth families of
  -- diffeomorphisms, so the pullbacks `(Φ p ^ k)^* K₀ p` are jointly smooth.
  refine contMDiff_seamFamily_family_of_contMDiff_seamStructure hΦ hK₀ fun k ↦ ?_
  refine SmoothAlmostComplexStructure.contMDiff_pullback_family_of_contMDiff
    (h := fun p ↦ Φ p ^ k) (Diffeomorph.contMDiff_zpow_apply hΦs hΦs' k) ?_ hs
  simpa only [zpow_neg, Diffeomorph.inv_apply] using
    Diffeomorph.contMDiff_zpow_apply hΦs hΦs' (-k)

end Family

/-- The vertical family is jointly smooth in $`((s, t), x)`. -/
theorem contMDiff_seamFamily :
    ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun p ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 (LinearMap.toContinuousLinearMap (seamFamily hσ hJ₀ p).toLinearMap)) :=
  -- This is the case of the constant family, with parameter in `M` itself.
  (contMDiff_seamFamily_family hσ (IP := I) (K₀ := fun _ : M ↦ J₀) (fun _ ↦ hJ₀)
    (J₀.toEndomorphism.contMDiff.comp contMDiff_snd)).comp (contMDiff_snd.prodMk contMDiff_id)

/-- The vertical family is periodic in $`s`. -/
theorem seamFamily_add_fst (p : (ℝ × ℝ) × M) :
    seamFamily hσ hJ₀ (p.1 + (1, 0), p.2) = seamFamily hσ hJ₀ p :=
  seamExtensionFamily_add_fst p

/-- The seam identity
$`d\varphi^{-1} \circ K_{(s,t),x} = K_{(s,t+1),\varphi^{-1} x} \circ d\varphi^{-1}`. -/
theorem mfderiv_symm_seamFamily (p : (ℝ × ℝ) × M) (v : TangentSpace I p.2) :
    mfderiv I I φ.symm p.2 (seamFamily hσ hJ₀ p v) =
      seamFamily hσ hJ₀ (p.1 + (0, 1), φ.symm p.2) (mfderiv I I φ.symm p.2 v) :=
  mfderiv_symm_seamExtensionFamily p v

/-- Every member of the vertical family is compatible with {lean}`σ`. -/
theorem compatible_seamFamily (hσn : σ.IsNondegenerate) (p : (ℝ × ℝ) × M) :
    (hσn.symplecticFormAt p.2).Compatible (seamFamily hσ hJ₀ p) :=
  compatible_seamExtensionFamily hσ (fun t _ ↦ compatible_seamPath hσ hJ₀ t) hσn p

/-- On the collar of width $`1/3` around the integer time {lean}`k`, the vertical family is
$`J_k = (\varphi^k)^* J_0`. -/
theorem seamFamily_of_mem_Icc {k : ℤ} {s t : ℝ} (ht : t ∈ Icc ((k : ℝ) - 1 / 3) (k + 1 / 3))
    (x : M) :
    seamFamily hσ hJ₀ ((s, t), x) =
      (seamStructure φ J₀ k).almostComplexStructureAt x := by
  rw [seamFamily_eq_seamExtensionFamily, seamExtensionFamily_def,
    seamExtension_seamPath_of_mem_Icc hσ hJ₀ ⟨ht.1, by linarith [ht.2]⟩,
    seamPath_of_le hσ hJ₀ (by linarith [ht.2]), seamStructure]

/-- Around time zero, for $`|t| \le 1/3`, the vertical family is {lean}`J₀`. -/
theorem seamFamily_eq_of_mem_Icc {s t : ℝ} (ht : t ∈ Icc (-(1 / 3) : ℝ) (1 / 3)) (x : M) :
    seamFamily hσ hJ₀ ((s, t), x) = J₀.almostComplexStructureAt x := by
  rw [seamFamily_of_mem_Icc hσ hJ₀ (k := 0) (by simpa using ht), seamStructure_zero]

/-! ### Conjugacies -/

section Conjugacy

variable {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold I' ∞ N] {ψ : N ≃ₘ⟮I', I'⟯ N}
  {τ : SmoothTwoForm I' N} (hτ : SmoothForm.mpullback ψ ψ.contMDiff τ = τ)
  {J₀' : SmoothAlmostComplexStructure I' N} (hJ₀' : τ.Compatible J₀')
  (e : M ≃ₘ⟮I, I'⟯ N) (h : Semiconj e φ ψ)

include h in
/-- For a conjugacy {lean}`e` from {lean}`φ` to {lean}`ψ`, the structures
$`(\varphi^k)^* (e^* J_0')` are the pullbacks along {lean}`e` of the structures $`(\psi^k)^* J_0'`.
-/
theorem seamStructure_pullback (k : ℤ) :
    seamStructure φ (J₀'.pullback e) k = (seamStructure ψ J₀' k).pullback e := by
  rw [seamStructure, seamStructure,
    SmoothAlmostComplexStructure.pullback_zpow_pullback_of_semiconj e h]

include h in
/-- For a conjugacy {lean}`e` from {lean}`φ` to {lean}`ψ` pulling {lean}`J₀'` back to {lean}`J₀`,
the Cayley collar path of $`(\varphi, J_0)` is the pullback along {lean}`e` of the Cayley collar
path of $`(\psi, J_0')`. The two-forms need not be related: the Cayley path only depends on its
endpoints. -/
theorem seamPath_eq_pullback (heJ : J₀'.pullback e = J₀) (t : ℝ) :
    seamPath hσ hJ₀ t = (seamPath hτ hJ₀' t).pullback e := by
  subst heJ
  rw [seamPath, seamPath, SmoothTwoForm.Compatible.pullback_cayleyPath]
  exact SmoothTwoForm.Compatible.cayleyPath_congr _ _ _ _ (seamStructure_pullback e h 0)
    (seamStructure_pullback e h 1) _

include h in
/-- For a conjugacy {lean}`e` from {lean}`φ` to {lean}`ψ` pulling {lean}`J₀'` back to {lean}`J₀`,
the differentials of {lean}`e` intertwine the seam family of $`(\varphi, J_0)` with the seam family
of $`(\psi, J_0')`. -/
theorem mfderiv_seamFamily_of_semiconj (heJ : J₀'.pullback e = J₀) (p : (ℝ × ℝ) × M)
    (v : TangentSpace I p.2) :
    mfderiv I I' e p.2 (seamFamily hσ hJ₀ p v) =
      seamFamily hτ hJ₀' (p.1, e p.2) (mfderiv I I' e p.2 v) :=
  mfderiv_seamExtensionFamily_of_semiconj e h
    (fun t _ ↦ seamPath_eq_pullback hσ hJ₀ hτ hJ₀' e h heJ t) p v

end Conjugacy

/-! ### The descended structure -/

variable [T2Space M] [LocallyCompactSpace M]

/-- The block almost complex structure on $`(\mathbb{R} / \mathbb{Z}) \times Y_{\varphi}` descended
from the seam-compatible vertical family built from {lean}`J₀`. It sends $`\partial_s` to the
suspension vector field $`T` and restricts to {lean}`J₀` on the vertical tangent spaces over the
times $`t` with $`|t| \le 1/3`. -/
def seamAlmostComplexStructure :
    SmoothAlmostComplexStructure (𝓘(ℝ).prod (𝓘(ℝ).prod I))
      (UnitAddCircle × SmoothMappingTorus φ) :=
  suspensionAlmostComplexStructure φ (contMDiff_seamFamily hσ hJ₀) (seamFamily_add_fst hσ hJ₀)
    (mfderiv_symm_seamFamily hσ hJ₀)

/-- The seam structure is the block structure descended from the seam family. -/
theorem seamAlmostComplexStructure_def :
    seamAlmostComplexStructure hσ hJ₀ = suspensionAlmostComplexStructure φ
      (contMDiff_seamFamily hσ hJ₀) (seamFamily_add_fst hσ hJ₀)
      (mfderiv_symm_seamFamily hσ hJ₀) := by
  rw [seamAlmostComplexStructure]

/-- In the coordinates $`(s, t, x)`, the descended structure sends
$`a \partial_s + b \partial_t + v` at $`([s], [t, x])` to
$`-b \partial_s + a \partial_t + K_{(s,t),x} v`. -/
theorem seamAlmostComplexStructure_mk_apply (s t : ℝ) (x : M) (a b : ℝ) (v : TangentSpace I x) :
    seamAlmostComplexStructure hσ hJ₀ ((s : UnitAddCircle), mk φ t x)
        ((Manifold.tangentSpaceProdEquiv _).symm
          (a, mfderiv (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) (uncurry (mk φ)) (t, x)
            ((Manifold.tangentSpaceProdEquiv (t, x)).symm (b, v)))) =
      (Manifold.tangentSpaceProdEquiv _).symm
        (-b, mfderiv (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) (uncurry (mk φ)) (t, x)
          ((Manifold.tangentSpaceProdEquiv (t, x)).symm (a, seamFamily hσ hJ₀ ((s, t), x) v))) :=
  suspensionAlmostComplexStructure_mk φ _ _ _ s t x a b v

/-- On the fibres over the times {lean}`t` with $`|t| \le 1/3`, in the coordinates $`(s, t, x)`, the
descended structure sends $`a \partial_s + b \partial_t + v` to
$`-b \partial_s + a \partial_t + J_0 v`. -/
theorem seamAlmostComplexStructure_mk {s t : ℝ} (ht : t ∈ Icc (-(1 / 3) : ℝ) (1 / 3)) (x : M)
    (a b : ℝ) (v : TangentSpace I x) :
    seamAlmostComplexStructure hσ hJ₀ ((s : UnitAddCircle), mk φ t x)
        ((Manifold.tangentSpaceProdEquiv _).symm
          (a, mfderiv (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) (uncurry (mk φ)) (t, x)
            ((Manifold.tangentSpaceProdEquiv (t, x)).symm (b, v)))) =
      (Manifold.tangentSpaceProdEquiv _).symm
        (-b, mfderiv (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) (uncurry (mk φ)) (t, x)
          ((Manifold.tangentSpaceProdEquiv (t, x)).symm (a, J₀ x v))) := by
  rw [seamAlmostComplexStructure_mk_apply, seamFamily_eq_of_mem_Icc hσ hJ₀ ht,
    SmoothAlmostComplexStructure.almostComplexStructureAt_apply]

/-- The descended structure sends $`\partial_s` to the suspension vector field $`T` at every point.
-/
theorem seamAlmostComplexStructure_apply_symm_one_zero
    (y : UnitAddCircle × SmoothMappingTorus φ) :
    seamAlmostComplexStructure hσ hJ₀ y ((Manifold.tangentSpaceProdEquiv y).symm ((1 : ℝ), 0)) =
      (Manifold.tangentSpaceProdEquiv y).symm ((0 : ℝ), timeVectorField φ y.2) :=
  suspensionAlmostComplexStructure_apply_symm_one_zero φ _ _ _ y

/-- The descended structure is compatible with the suspension form
$`\Omega = ds \land dt + \sigma_v`. -/
theorem compatible_seamAlmostComplexStructure :
    (suspensionForm φ σ hσ).Compatible (seamAlmostComplexStructure hσ hJ₀) :=
  compatible_suspensionAlmostComplexStructure φ _ _ _ hJ₀.isNondegenerate
    (compatible_seamFamily hσ hJ₀ hJ₀.isNondegenerate)

section Family

variable {EP HP P : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP] [TopologicalSpace HP]
  {IP : ModelWithCorners ℝ EP HP} [TopologicalSpace P] [ChartedSpace HP P]
  {K₀ : P → SmoothAlmostComplexStructure I M} (hK₀ : ∀ p, σ.Compatible (K₀ p))
  (hs : ContMDiff (IP.prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
    (fun q : P × M ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) q.2
      ((K₀ q.1).toEndomorphism q.2)))

include hs in
/-- For a family $`K_0 p` of {lean}`σ`-compatible structures depending smoothly on a parameter $`p`
in a manifold {lean}`P`, the compatible block structures on
$`(\mathbb{R} / \mathbb{Z}) \times Y_{\varphi}` built from the $`K_0 p` depend smoothly on the
parameter: $`(p, y) \mapsto (J_p)_y` is a smooth section of the tangent endomorphism bundle along
the projection
$`P \times ((\mathbb{R} / \mathbb{Z}) \times Y_{\varphi}) \to (\mathbb{R} / \mathbb{Z}) \times Y_{\varphi}`.
-/
theorem contMDiff_seamAlmostComplexStructure_family :
    ContMDiff (IP.prod (𝓘(ℝ).prod (𝓘(ℝ).prod I)))
      ((𝓘(ℝ).prod (𝓘(ℝ).prod I)).prod 𝓘(ℝ, (ℝ × (ℝ × E)) →L[ℝ] ℝ × (ℝ × E))) ∞
      (fun r : P × (UnitAddCircle × SmoothMappingTorus φ) ↦
        TotalSpace.mk' ((ℝ × (ℝ × E)) →L[ℝ] ℝ × (ℝ × E))
          (E := fun y : UnitAddCircle × SmoothMappingTorus φ ↦
            TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) y →L[ℝ]
              TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) y) r.2
          ((seamAlmostComplexStructure hσ (hK₀ r.1)).toEndomorphism r.2)) :=
  contMDiff_suspensionAlmostComplexStructure_family φ
    (K := fun p ↦ seamFamily hσ (hK₀ p)) (contMDiff_seamFamily_family hσ hK₀ hs)
    (fun p ↦ seamFamily_add_fst hσ (hK₀ p)) (fun p ↦ mfderiv_symm_seamFamily hσ (hK₀ p))

end Family

end TauCeti.SmoothMappingTorus
