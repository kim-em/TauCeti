/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Adeles.Fourier.AdeleTensor.SchwartzBruhat
public import TauCeti.Topology.Algebra.Module.GeneralLinearGroup
import TauCeti.Algebra.Module.Equiv.Basic
import TauCeti.LinearAlgebra.TensorProduct.Basis
import TauCeti.NumberTheory.NumberField.Global.Adeles.Fourier.SchwartzBruhat.LatticeSum
import TauCeti.Topology.Algebra.Module.Equiv.SMul
import TauCeti.Topology.Algebra.Module.ModuleTopology
import scripts.DocRoles

set_option doc.verso true

/-!
# Uniform convergence and continuity of lattice sums on adelic vector spaces

Let $`K` be a number field with adeles $`\mathbb{A} = K_{\infty} \times \mathbb{A}_f`, let $`V` be a
finite-dimensional $`K`-vector space with $`V_{\mathbb{A}} = \mathbb{A} \otimes_{K} V`, and let
$`f \in S(V_{\mathbb{A}})`
({forward_lean (ns := TauCeti.GlobalNumberFields)}`adeleTensorSchwartzBruhat`). This file proves
that the lattice sums $`\sum_{v \in V} |f (g (x + 1 \otimes v))|` converge uniformly for $`x` and
$`g` in compact sets
({forward (full := TauCeti.GlobalNumberFields.tendstoUniformlyOn_tsum_norm_comp_linearEquiv_add_one_tmul)}`tendstoUniformlyOn_tsum_norm_comp_linearEquiv_add_one_tmul`),
and the same for the transform $`\hat{f}` for any nondegenerate $`B`
({forward (full := TauCeti.GlobalNumberFields.tendstoUniformlyOn_tsum_norm_fourierIntegral_comp_linearEquiv_add_one_tmul)}`tendstoUniformlyOn_tsum_norm_fourierIntegral_comp_linearEquiv_add_one_tmul`).

Mathlib puts no topology on the group of $`\mathbb{A}`-linear automorphisms of $`V_{\mathbb{A}}`, so
$`g` runs through a family $`G(p)` indexed by a topological space $`X` such that
$`p \mapsto (G p)^{-1} y` is continuous for every $`y`. This covers every topology on
$`\operatorname{GL}(V_{\mathbb{A}})` making $`g \mapsto g^{-1} y` continuous (take
$`X = \operatorname{GL}(V_{\mathbb{A}})` and $`G = \operatorname{id}`), for instance
$`\operatorname{GL}_n(\mathbb{A})` acting through a basis, and the ideles acting by scalars
({forward (full := TauCeti.GlobalNumberFields.tendstoUniformlyOn_tsum_norm_comp_smul_add_one_tmul)}`tendstoUniformlyOn_tsum_norm_comp_smul_add_one_tmul`).
Only the continuity of the inverses enters, since the bound uses that
$`x + 1 \otimes v = g^{-1} (g (x + 1 \otimes v))` stays controlled by $`g (x + 1 \otimes v)`. It
cannot be dropped: over $`\mathbb{Q}`, the adeles $`a_n` equal to $`1` except for $`p_n` at the
$`n`-th prime tend to $`1` in $`\mathbb{A}`, but $`\sum_{\xi \in \mathbb{Q}} |f(a_n \xi)|` for
$`f = \exp(-\pi x_\infty^2) \otimes 1_{\prod \mathbb{Z}_p}` grows like $`p_n`.

On $`\operatorname{GL}(V_{\mathbb{A}})`, the group of $`\mathbb{A}`-linear automorphisms of
$`V_{\mathbb{A}}`, itself this file uses the topology of
{module}`TauCeti.Topology.Algebra.Module.GeneralLinearGroup`: an automorphism is recorded through
itself and its inverse in the endomorphism algebra with its module topology, so that a family $`G`
is continuous exactly when $`G` and $`G^{-1}` are continuous into the endomorphisms. For this
topology $`\operatorname{GL}(V_{\mathbb{A}})` is a locally compact group, the action on
$`V_{\mathbb{A}}` and its inverse are jointly continuous, and the lattice sums converge locally
uniformly on $`\operatorname{GL}(V_{\mathbb{A}}) \times V_{\mathbb{A}}`
({forward (full := TauCeti.GlobalNumberFields.tendstoLocallyUniformly_tsum_comp_linearEquiv_add_one_tmul)}`tendstoLocallyUniformly_tsum_comp_linearEquiv_add_one_tmul`).
Hence $`(g, x) \mapsto \sum_{v \in V} f (g (x + 1 \otimes v))` is continuous
({forward (full := TauCeti.GlobalNumberFields.continuous_tsum_comp_linearEquiv_add_one_tmul)}`continuous_tsum_comp_linearEquiv_add_one_tmul`),
and so is its composite with continuous families of automorphisms and points
({forward}`Continuous.tsum_comp_linearEquiv_add_one_tmul`), with the ideles acting by scalars
({forward (full := TauCeti.GlobalNumberFields.continuous_tsum_comp_smul_add_one_tmul)}`continuous_tsum_comp_smul_add_one_tmul`)
as a special case.

The proof gives a summable majorant
({forward (full := TauCeti.GlobalNumberFields.exists_summable_forall_norm_comp_linearEquiv_add_one_tmul_le)}`exists_summable_forall_norm_comp_linearEquiv_add_one_tmul_le`).
In the coordinates of a basis, $`g` becomes an $`\mathbb{A}`-linear automorphism $`T` of
$`\mathbb{A}^n`, $`f` an element of $`S(\mathbb{A}^n)` and $`1 \otimes v` the point of $`K^n` given
by the coordinates of $`v`, so the majorant is the one on $`\mathbb{A}^n` from
{module}`TauCeti.NumberTheory.NumberField.Global.Adeles.Fourier.SchwartzBruhat.LatticeSum`
({name (full := TauCeti.GlobalNumberFields.exists_summable_forall_norm_comp_linearEquiv_add_algebraMap_le)}`exists_summable_forall_norm_comp_linearEquiv_add_algebraMap_le`).
That argument generalises the one-idele proof first given in Tau Ceti for
{name (scope := "TauCeti.NumberTheory.NumberField.Global.Adeles.Fourier.Theta.Basic")}`TauCeti.GlobalNumberFields.exists_summable_forall_norm_comp_mul_add_algebraMap_le`
on $`\mathbb{A}_K`, which is now the case {forward_lean}`ι = Unit` with ideles acting by scalars.

## Main results

* {forward}`TauCeti.GlobalNumberFields.exists_summable_forall_norm_comp_linearEquiv_add_one_tmul_le`:
  a summable majorant for $`\|f (g (x + 1 \otimes v))\|` over $`v \in V`, uniform on compact sets.
* {forward}`TauCeti.GlobalNumberFields.tendstoUniformlyOn_tsum_norm_comp_linearEquiv_add_one_tmul`,
  {forward}`TauCeti.GlobalNumberFields.tendstoUniformlyOn_tsum_comp_linearEquiv_add_one_tmul`:
  uniform convergence of $`\sum_{v \in V} |f (g (x + 1 \otimes v))|` and
  $`\sum_{v \in V} f (g (x + 1 \otimes v))` on compact sets.
* {forward (full := TauCeti.GlobalNumberFields.tendstoUniformlyOn_tsum_norm_fourierIntegral_comp_linearEquiv_add_one_tmul)}`tendstoUniformlyOn_tsum_norm_fourierIntegral_comp_linearEquiv_add_one_tmul`
  (in the namespace TauCeti.GlobalNumberFields): the same for the transform $`\hat{f}`.
* {forward}`TauCeti.GlobalNumberFields.tendstoUniformlyOn_tsum_norm_comp_smul_add_one_tmul`: the
  case of ideles acting by scalars.
* {forward}`TauCeti.GlobalNumberFields.tendstoLocallyUniformly_tsum_norm_comp_linearEquiv_add_one_tmul`,
  {forward}`TauCeti.GlobalNumberFields.tendstoLocallyUniformly_tsum_comp_linearEquiv_add_one_tmul`:
  locally uniform convergence on $`\operatorname{GL}(V_{\mathbb{A}}) \times V_{\mathbb{A}}`.
* {forward}`TauCeti.GlobalNumberFields.continuous_tsum_comp_linearEquiv_add_one_tmul`: continuity of
  $`(g, x) \mapsto \sum_{v \in V} f (g (x + 1 \otimes v))` on
  $`\operatorname{GL}(V_{\mathbb{A}}) \times V_{\mathbb{A}}`, and
  {forward (full := TauCeti.GlobalNumberFields.continuous_tsum_fourierIntegral_comp_linearEquiv_add_one_tmul)}`continuous_tsum_fourierIntegral_comp_linearEquiv_add_one_tmul`
  (in the namespace TauCeti.GlobalNumberFields) for $`\hat{f}`.
* {forward}`Continuous.tsum_comp_linearEquiv_add_one_tmul`: continuity along continuous families.

## References

* J. Tate, _Fourier analysis in number fields and Hecke's zeta-functions_, in J. W. S. Cassels
  and A. Fröhlich, eds., _Algebraic Number Theory_ (1967), §4.2.
* A. Weil, _Basic Number Theory_, Chapter VII, §2.
-/

public section

noncomputable section

open Function Module NumberField
open scoped NumberField.AdeleRing TensorProduct

namespace TauCeti.GlobalNumberFields

variable {K : Type*} [Field K] [NumberField K] {X : Type*} [TopologicalSpace X]
  {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [TopologicalSpace (𝔸[K] ⊗[K] V)] [IsModuleTopology 𝔸[K] (𝔸[K] ⊗[K] V)]

/-- *Uniform domination of lattice sums on $`V_{\mathbb{A}}`.* Let $`G(p)` be $`\mathbb{A}`-linear
automorphisms of $`V_{\mathbb{A}}`, indexed by a topological space {lean}`X`, such that
$`p \mapsto (G p)^{-1} y` is continuous for every $`y`. For $`f \in S(V_{\mathbb{A}})` and a compact
set {lean}`S` of pairs $`(p, x)`, there is a summable $`u` on {lean}`V` with
$`\|f (G p (x + 1 \otimes v))\| \le u v` for all $`v \in V` and $`(p, x) \in S`. -/
theorem exists_summable_forall_norm_comp_linearEquiv_add_one_tmul_le
    (G : X → (𝔸[K] ⊗[K] V) ≃ₗ[𝔸[K]] (𝔸[K] ⊗[K] V)) (hG : ∀ y, Continuous fun p ↦ (G p).symm y)
    {f : 𝔸[K] ⊗[K] V → ℂ} (hf : f ∈ adeleTensorSchwartzBruhat K V)
    {S : Set (X × (𝔸[K] ⊗[K] V))} (hS : IsCompact S) :
    ∃ u : V → ℝ, Summable u ∧ ∀ v : V, ∀ p ∈ S, ‖f (G p.1 (p.2 + 1 ⊗ₜ v))‖ ≤ u v := by
  set b := Module.finBasis K V
  set e := TauCeti.ModuleTopology.equivFunHomeomorph (b.baseChange 𝔸[K])
  let T : X → _ := fun p ↦ (b.baseChange 𝔸[K]).equivFun.symm.trans
    ((G p).trans (b.baseChange 𝔸[K]).equivFun)
  have hT (y : Fin (finrank K V) → 𝔸[K]) : Continuous fun p ↦ (T p).symm y := by
    convert e.continuous.comp (hG (e.symm y)) using 1
    funext p
    simp [T, e]
  obtain ⟨u, hu, hfu⟩ := exists_summable_forall_norm_comp_linearEquiv_add_algebraMap_le T hT
    ((mem_adeleTensorSchwartzBruhat_iff b).1 hf)
    (hS.image (continuous_fst.prodMk (e.continuous.comp continuous_snd)))
  refine ⟨fun v ↦ u (b.equivFun v), hu.comp_injective b.equivFun.injective, fun v p hp ↦ ?_⟩
  convert hfu (b.equivFun v) (p.1, e p.2) ⟨p, hp, rfl⟩ using 2
  rw [← funext (b.baseChange_equivFun_one_tmul v)]
  simp only [T, e, comp_apply, TauCeti.ModuleTopology.equivFunHomeomorph_apply]
  rw [← map_add, LinearEquiv.trans_apply, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply,
    LinearEquiv.symm_apply_apply]

/-- *Uniform convergence of lattice sums on $`V_{\mathbb{A}}`.* For $`f \in S(V_{\mathbb{A}})` the
series $`\sum_{v \in V} |f (g (x + 1 \otimes v))|` converges uniformly for $`(g, x)` in a compact
set, where $`g = G(p)` runs through $`\mathbb{A}`-linear automorphisms of $`V_{\mathbb{A}}` such
that $`p \mapsto g^{-1} y` is continuous for every $`y`. -/
theorem tendstoUniformlyOn_tsum_norm_comp_linearEquiv_add_one_tmul
    (G : X → (𝔸[K] ⊗[K] V) ≃ₗ[𝔸[K]] (𝔸[K] ⊗[K] V)) (hG : ∀ y, Continuous fun p ↦ (G p).symm y)
    {f : 𝔸[K] ⊗[K] V → ℂ} (hf : f ∈ adeleTensorSchwartzBruhat K V)
    {S : Set (X × (𝔸[K] ⊗[K] V))} (hS : IsCompact S) :
    TendstoUniformlyOn (fun s p ↦ ∑ v ∈ s, ‖f (G p.1 (p.2 + 1 ⊗ₜ v))‖)
      (fun p ↦ ∑' v : V, ‖f (G p.1 (p.2 + 1 ⊗ₜ v))‖) Filter.atTop S := by
  obtain ⟨u, hu, hfu⟩ := exists_summable_forall_norm_comp_linearEquiv_add_one_tmul_le G hG hf hS
  exact tendstoUniformlyOn_tsum hu fun v p hp ↦ (norm_norm _).trans_le (hfu v p hp)

/-- For $`f \in S(V_{\mathbb{A}})` the series $`\sum_{v \in V} f (g (x + 1 \otimes v))` converges
uniformly for $`(g, x)` in a compact set, where $`g = G(p)` runs through $`\mathbb{A}`-linear
automorphisms of $`V_{\mathbb{A}}` such that $`p \mapsto g^{-1} y` is continuous for every $`y`. -/
theorem tendstoUniformlyOn_tsum_comp_linearEquiv_add_one_tmul
    (G : X → (𝔸[K] ⊗[K] V) ≃ₗ[𝔸[K]] (𝔸[K] ⊗[K] V)) (hG : ∀ y, Continuous fun p ↦ (G p).symm y)
    {f : 𝔸[K] ⊗[K] V → ℂ} (hf : f ∈ adeleTensorSchwartzBruhat K V)
    {S : Set (X × (𝔸[K] ⊗[K] V))} (hS : IsCompact S) :
    TendstoUniformlyOn (fun s p ↦ ∑ v ∈ s, f (G p.1 (p.2 + 1 ⊗ₜ v)))
      (fun p ↦ ∑' v : V, f (G p.1 (p.2 + 1 ⊗ₜ v))) Filter.atTop S := by
  obtain ⟨u, hu, hfu⟩ := exists_summable_forall_norm_comp_linearEquiv_add_one_tmul_le G hG hf hS
  exact tendstoUniformlyOn_tsum hu hfu

/-- *Uniform convergence of lattice sums on $`V_{\mathbb{A}}` for ideles acting by scalars.* For
$`f \in S(V_{\mathbb{A}})` the series $`\sum_{v \in V} |f (a (x + 1 \otimes v))|` converges
uniformly for $`(a, x)` in a compact set of pairs of an idele and a point of $`V_{\mathbb{A}}`. -/
theorem tendstoUniformlyOn_tsum_norm_comp_smul_add_one_tmul {f : 𝔸[K] ⊗[K] V → ℂ}
    (hf : f ∈ adeleTensorSchwartzBruhat K V) {S : Set (IdeleGroup (𝓞 K) K × (𝔸[K] ⊗[K] V))}
    (hS : IsCompact S) :
    TendstoUniformlyOn (fun s p ↦ ∑ v ∈ s, ‖f ((p.1 : 𝔸[K]) • (p.2 + 1 ⊗ₜ v))‖)
      (fun p ↦ ∑' v : V, ‖f ((p.1 : 𝔸[K]) • (p.2 + 1 ⊗ₜ v))‖) Filter.atTop S := by
  simpa only [LinearEquiv.smulOfUnit_apply] using
    tendstoUniformlyOn_tsum_norm_comp_linearEquiv_add_one_tmul (fun a ↦ LinearEquiv.smulOfUnit a)
      LinearEquiv.continuous_smulOfUnit_symm_apply hf hS

/-! ### Continuity on $`\operatorname{GL}(V_{\mathbb{A}}) \times V_{\mathbb{A}}` -/

/-- *Locally uniform convergence of lattice sums on
$`\operatorname{GL}(V_{\mathbb{A}}) \times V_{\mathbb{A}}`.* For $`f \in S(V_{\mathbb{A}})` the
series $`\sum_{v \in V} |f (g (x + 1 \otimes v))|` converges locally uniformly in $`(g, x)`, where
the $`\mathbb{A}`-linear automorphisms $`g` of $`V_{\mathbb{A}}` carry the topology of $`g` and
$`g^{-1}` as endomorphisms. -/
theorem tendstoLocallyUniformly_tsum_norm_comp_linearEquiv_add_one_tmul {f : 𝔸[K] ⊗[K] V → ℂ}
    (hf : f ∈ adeleTensorSchwartzBruhat K V) :
    TendstoLocallyUniformly
      (fun s (p : ((𝔸[K] ⊗[K] V) ≃ₗ[𝔸[K]] (𝔸[K] ⊗[K] V)) × (𝔸[K] ⊗[K] V)) ↦
        ∑ v ∈ s, ‖f (p.1 (p.2 + 1 ⊗ₜ v))‖)
      (fun p ↦ ∑' v : V, ‖f (p.1 (p.2 + 1 ⊗ₜ v))‖) Filter.atTop :=
  tendstoLocallyUniformly_iff_forall_isCompact.2 fun _ hS ↦
    tendstoUniformlyOn_tsum_norm_comp_linearEquiv_add_one_tmul (fun g ↦ g)
      (fun _ ↦ continuous_linearEquiv_symm_apply.comp (continuous_id.prodMk continuous_const)) hf hS

/-- For $`f \in S(V_{\mathbb{A}})` the series $`\sum_{v \in V} f (g (x + 1 \otimes v))` converges
locally uniformly in $`(g, x) \in \operatorname{GL}(V_{\mathbb{A}}) \times V_{\mathbb{A}}`, where
$`g` carries the topology of $`g` and $`g^{-1}` as endomorphisms. -/
theorem tendstoLocallyUniformly_tsum_comp_linearEquiv_add_one_tmul {f : 𝔸[K] ⊗[K] V → ℂ}
    (hf : f ∈ adeleTensorSchwartzBruhat K V) :
    TendstoLocallyUniformly
      (fun s (p : ((𝔸[K] ⊗[K] V) ≃ₗ[𝔸[K]] (𝔸[K] ⊗[K] V)) × (𝔸[K] ⊗[K] V)) ↦
        ∑ v ∈ s, f (p.1 (p.2 + 1 ⊗ₜ v)))
      (fun p ↦ ∑' v : V, f (p.1 (p.2 + 1 ⊗ₜ v))) Filter.atTop :=
  tendstoLocallyUniformly_iff_forall_isCompact.2 fun _ hS ↦
    tendstoUniformlyOn_tsum_comp_linearEquiv_add_one_tmul (fun g ↦ g)
      (fun _ ↦ continuous_linearEquiv_symm_apply.comp (continuous_id.prodMk continuous_const)) hf hS

/-- *Continuity of lattice sums on $`\operatorname{GL}(V_{\mathbb{A}}) \times V_{\mathbb{A}}`.* For
$`f \in S(V_{\mathbb{A}})` the function $`(g, x) \mapsto \sum_{v \in V} f (g (x + 1 \otimes v))` is
continuous, where the $`\mathbb{A}`-linear automorphisms $`g` of $`V_{\mathbb{A}}` carry the
topology of $`g` and $`g^{-1}` as endomorphisms. -/
theorem continuous_tsum_comp_linearEquiv_add_one_tmul {f : 𝔸[K] ⊗[K] V → ℂ}
    (hf : f ∈ adeleTensorSchwartzBruhat K V) :
    Continuous fun p : ((𝔸[K] ⊗[K] V) ≃ₗ[𝔸[K]] (𝔸[K] ⊗[K] V)) × (𝔸[K] ⊗[K] V) ↦
      ∑' v : V, f (p.1 (p.2 + 1 ⊗ₜ v)) :=
  (tendstoLocallyUniformly_tsum_comp_linearEquiv_add_one_tmul hf).continuous <|
    Filter.Frequently.of_forall fun s ↦ continuous_finsetSum s fun _ _ ↦
      (continuous_of_mem_adeleTensorSchwartzBruhat hf).comp <| continuous_linearEquiv_apply.comp <|
        continuous_fst.prodMk (continuous_snd.add continuous_const)

/-- *Continuity of lattice sums along continuous families.* For $`f \in S(V_{\mathbb{A}})`, a
continuous family {lean}`G` of $`\mathbb{A}`-linear automorphisms of $`V_{\mathbb{A}}`
(equivalently, $`p \mapsto G p` and $`p \mapsto (G p)^{-1}` are continuous into the endomorphisms,
{name}`TauCeti.continuous_linearEquiv_iff`) and a continuous family {lean}`x` of points of
$`V_{\mathbb{A}}`, the function $`p \mapsto \sum_{v \in V} f(G(p)(x(p) + 1 \otimes v))` is
continuous. -/
theorem _root_.Continuous.tsum_comp_linearEquiv_add_one_tmul
    {G : X → (𝔸[K] ⊗[K] V) ≃ₗ[𝔸[K]] (𝔸[K] ⊗[K] V)} (hG : Continuous G)
    {x : X → 𝔸[K] ⊗[K] V} (hx : Continuous x) {f : 𝔸[K] ⊗[K] V → ℂ}
    (hf : f ∈ adeleTensorSchwartzBruhat K V) :
    Continuous fun p ↦ ∑' v : V, f (G p (x p + 1 ⊗ₜ v)) :=
  (continuous_tsum_comp_linearEquiv_add_one_tmul hf).comp (hG.prodMk hx)

/-- *Continuity of lattice sums for ideles acting by scalars.* For $`f \in S(V_{\mathbb{A}})` the
function $`(a, x) \mapsto \sum_{v \in V} f (a (x + 1 \otimes v))` of an idele and a point of
$`V_{\mathbb{A}}` is continuous. -/
theorem continuous_tsum_comp_smul_add_one_tmul {f : 𝔸[K] ⊗[K] V → ℂ}
    (hf : f ∈ adeleTensorSchwartzBruhat K V) :
    Continuous fun p : IdeleGroup (𝓞 K) K × (𝔸[K] ⊗[K] V) ↦
      ∑' v : V, f ((p.1 : 𝔸[K]) • (p.2 + 1 ⊗ₜ v)) := by
  simpa only [Function.comp_apply, LinearEquiv.smulOfUnit_apply] using
    ((continuous_linearEquiv_smulOfUnit (V := 𝔸[K] ⊗[K] V)).comp
      continuous_fst).tsum_comp_linearEquiv_add_one_tmul continuous_snd hf

variable [MeasurableSpace (𝔸[K] ⊗[K] V)] [BorelSpace (𝔸[K] ⊗[K] V)] in
/-- *Continuity of lattice sums of the transform on
$`\operatorname{GL}(V_{\mathbb{A}}) \times V_{\mathbb{A}}`.* For a nondegenerate bilinear form
{lean}`B` on {lean}`V` and $`f \in S(V_{\mathbb{A}})`, the function
$`(g, x) \mapsto \sum_{v \in V} \hat{f} (g (x + 1 \otimes v))` of the transform $`\hat{f}` for
$`\psi (B_{\mathbb{A}} (\cdot, \cdot))` and the self-dual measure is continuous, where $`g` carries
the topology of $`g` and $`g^{-1}` as endomorphisms. -/
theorem continuous_tsum_fourierIntegral_comp_linearEquiv_add_one_tmul
    {B : LinearMap.BilinForm K V} (hB : B.Nondegenerate) {f : 𝔸[K] ⊗[K] V → ℂ}
    (hf : f ∈ adeleTensorSchwartzBruhat K V) :
    Continuous fun p : ((𝔸[K] ⊗[K] V) ≃ₗ[𝔸[K]] (𝔸[K] ⊗[K] V)) × (𝔸[K] ⊗[K] V) ↦
      ∑' v : V, VectorFourier.fourierIntegral (adeleAddChar K) (adeleTensorSelfDualHaar K V)
        (B.baseChange 𝔸[K]) f (p.1 (p.2 + 1 ⊗ₜ v)) :=
  continuous_tsum_comp_linearEquiv_add_one_tmul
    (fourierIntegral_mem_adeleTensorSchwartzBruhat hB hf)


variable [MeasurableSpace (𝔸[K] ⊗[K] V)] [BorelSpace (𝔸[K] ⊗[K] V)]

/-- *Uniform convergence of lattice sums of the transform on $`V_{\mathbb{A}}`.* For a nondegenerate
bilinear form {lean}`B` on {lean}`V` and $`f \in S(V_{\mathbb{A}})`, the series
$`\sum_{v \in V} |\hat{f} (g (x + 1 \otimes v))|` of the transform $`\hat{f}` for
$`\psi (B_{\mathbb{A}} (\cdot, \cdot))` and the self-dual measure converges uniformly for $`(g, x)`
in a compact set, where $`g = G(p)` runs through $`\mathbb{A}`-linear automorphisms of
$`V_{\mathbb{A}}` such that $`p \mapsto g^{-1} y` is continuous for every $`y`. -/
theorem tendstoUniformlyOn_tsum_norm_fourierIntegral_comp_linearEquiv_add_one_tmul
    {B : LinearMap.BilinForm K V} (hB : B.Nondegenerate)
    (G : X → (𝔸[K] ⊗[K] V) ≃ₗ[𝔸[K]] (𝔸[K] ⊗[K] V)) (hG : ∀ y, Continuous fun p ↦ (G p).symm y)
    {f : 𝔸[K] ⊗[K] V → ℂ} (hf : f ∈ adeleTensorSchwartzBruhat K V)
    {S : Set (X × (𝔸[K] ⊗[K] V))} (hS : IsCompact S) :
    TendstoUniformlyOn (fun s p ↦ ∑ v ∈ s, ‖VectorFourier.fourierIntegral (adeleAddChar K)
        (adeleTensorSelfDualHaar K V) (B.baseChange 𝔸[K]) f (G p.1 (p.2 + 1 ⊗ₜ v))‖)
      (fun p ↦ ∑' v : V, ‖VectorFourier.fourierIntegral (adeleAddChar K)
        (adeleTensorSelfDualHaar K V) (B.baseChange 𝔸[K]) f (G p.1 (p.2 + 1 ⊗ₜ v))‖)
      Filter.atTop S :=
  tendstoUniformlyOn_tsum_norm_comp_linearEquiv_add_one_tmul G hG
    (fourierIntegral_mem_adeleTensorSchwartzBruhat hB hf) hS

end TauCeti.GlobalNumberFields
