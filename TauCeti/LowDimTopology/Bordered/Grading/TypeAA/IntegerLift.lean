/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.AInfinity.Bimodule.Hom.OfUngraded
public import TauCeti.Algebra.Module.GradedModule.Coarsen
public import TauCeti.LowDimTopology.Bordered.Grading.TypeAA.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Integer lifts of the gradings of type $`AA` bimodules, their morphisms and homotopies

The bordered algebras $`A` and $`B` of Lipshitz, Ozsváth and Thurston are graded by nonabelian
groups $`G_A` and $`G_B` with distinguished central elements, and a type $`AA` bimodule $`{}_B M_A`
by a set $`S` carrying an action of $`G_B^{mop}` and an action of $`G_A`
({name}`TauCeti.UngradedAInfinityBimodule.IsGraded`, with $`l = \lambda^{-1} \in G_A` the degree of
the differentials). An *integer lift* of such a grading consists of homomorphisms
$`\varphi_A : G_A \to \mathbb{Z}` with $`\varphi_A(l) = 1` and $`\varphi_B : G_B \to \mathbb{Z}`,
together with a map $`\psi : S \to \mathbb{Z}` compatible with both actions,
$`\psi(g \cdot s) = \psi(s) - \varphi_A(g)` for $`g \in G_A` and
$`\psi(op h \cdot s) = \psi(s) - \varphi_B(h)` for $`h \in G_B`. It turns the gradings into
$`\mathbb{Z}`-gradings: the degree-$`k` pieces of the algebras are the sums of the pieces
$`\operatorname{Ag}(g)` with $`\varphi_A(g) = k` and $`\operatorname{Bg}(h)` with
$`\varphi_B(h) = k`, and that of the bimodule is the sum of the pieces $`\operatorname{Mg}(s)` with
$`\psi(s) = k` ({name}`TauCeti.coarsenGrading`). This is the two-sided counterpart of the integer
lifts of type $`A` modules
({module -checked}`TauCeti.LowDimTopology.Bordered.Grading.TypeA.IntegerLift`).

The bordered gradings are homological: the operation $`m_{i,1,j}` has degree $`\lambda^{i+j-1}`.
Since $`\varphi_A(\lambda) = -1`, the lifted degrees are cohomological: $`m_{i,1,j}` has lifted
degree $`1 - i - j`. So a graded type $`AA` bimodule is integer graded, in the sense of the
$`\mathbb{Z}`-graded $`A_\infty` bimodules of
{module}`TauCeti.Algebra.Homology.AInfinity.Bimodule.OfUngraded`, by the lifted gradings
({forward}`TauCeti.UngradedAInfinityBimodule.IsGraded.isIntGraded_coarsenGrading`).

Over a ring of characteristic two, when the gradings of nonunital DG algebra structures on $`A` and
$`B` are contained in the lifted gradings of the algebras and the grading of the bimodule is an
internal direct sum, the bimodule therefore becomes a $`\mathbb{Z}`-graded $`A_\infty` bimodule of
the general theory ({forward}`TauCeti.UngradedAInfinityBimodule.IsGraded.toAInfinityBimodule`), with
the same operations and with the lifted grading. This is its $`\mathbb{Z}`-cochain specialization.

The same lift applies to morphisms. A morphism of graded type $`AA` bimodules homogeneous of degree
$`c` ({name}`TauCeti.UngradedAInfinityBimoduleHom.IsHomogeneous`) has component $`f_{i,1,j}` of
degree $`c \lambda^{i+j}`, whose lift is $`\varphi_A(c) - i - j`. When $`\varphi_A(c) = 0`, as for
the homomorphisms of graded bimodules, which have degree $`c = 1`, the morphism is integer graded
({forward}`TauCeti.UngradedAInfinityBimoduleHom.IsHomogeneous.isIntGraded_coarsenGrading`), and so
it is a morphism between the $`\mathbb{Z}`-cochain specializations of the two bimodules, with the
same components
({forward}`TauCeti.UngradedAInfinityBimoduleHom.IsHomogeneous.toAInfinityBimoduleHom`). Likewise a
homotopy homogeneous for such a degree, whose component $`h_{i,1,j}` has degree $`c \lambda^{i+j+1}`
lifting to $`-i - j - 1`, is a homotopy between the specializations of the two morphisms
({forward}`TauCeti.UngradedAInfinityBimoduleHom.Homotopy.IsHomogeneous.toGradedHomotopy`).

## Main definitions

* {forward}`TauCeti.UngradedAInfinityBimodule.IsGraded.toAInfinityBimodule`: in characteristic two,
  a graded type $`AA` bimodule with an integer lift of its grading, as a $`\mathbb{Z}`-graded
  $`A_\infty` bimodule.
* {forward}`TauCeti.UngradedAInfinityBimoduleHom.IsHomogeneous.toAInfinityBimoduleHom`: in
  characteristic two, a homogeneous morphism of graded type $`AA` bimodules whose degree lifts to
  $`0`, as a morphism of their $`\mathbb{Z}`-cochain specializations.
* {forward}`TauCeti.UngradedAInfinityBimoduleHom.Homotopy.IsHomogeneous.toGradedHomotopy`: in
  characteristic two, a homogeneous homotopy between such morphisms, as a homotopy between their
  $`\mathbb{Z}`-cochain specializations.

## Main results

* {forward}`TauCeti.UngradedAInfinityBimodule.IsGraded.isIntGraded_coarsenGrading`: a graded type
  $`AA` bimodule is integer graded by the lifted gradings.
* {forward}`TauCeti.UngradedAInfinityBimodule.IsGraded.toAInfinityBimodule_m` and
  {forward}`TauCeti.UngradedAInfinityBimodule.IsGraded.toAInfinityBimodule_grading_piece`: the
  operations and the grading of the $`\mathbb{Z}`-graded bimodule.
* {forward}`TauCeti.UngradedAInfinityBimoduleHom.IsHomogeneous.isIntGraded_coarsenGrading`: a
  homogeneous morphism whose degree lifts to $`0` is integer graded by the lifted gradings.
* {forward}`TauCeti.UngradedAInfinityBimoduleHom.IsHomogeneous.component_toAInfinityBimoduleHom`:
  the components of the morphism of $`\mathbb{Z}`-cochain specializations.
* {forward}`TauCeti.UngradedAInfinityBimoduleHom.Homotopy.IsHomogeneous.isIntGraded_coarsenGrading`
  and
  {forward}`TauCeti.UngradedAInfinityBimoduleHom.Homotopy.IsHomogeneous.component_toGradedHomotopy`:
  the same for homotopies.

## References

* R. Lipshitz, P. S. Ozsváth and D. P. Thurston, _Bimodules in bordered Heegaard Floer homology_,
  Geom. Topol. *19* (2015), [arXiv:1003.0598](https://arxiv.org/abs/1003.0598), Section 2
  (gradings of $`A_\infty` bimodules by sets with commuting group actions).
* R. Lipshitz, P. S. Ozsváth and D. P. Thurston, _Bordered Heegaard Floer homology_, Mem. Amer.
  Math. Soc. *254* (2018), no. 1216, [arXiv:0810.0687](https://arxiv.org/abs/0810.0687), §3.3
  (the grading group of the bordered algebras and its central element $`\lambda`).
-/

public section

open MulOpposite

namespace TauCeti

namespace UngradedAInfinityBimodule

variable {R A B M : Type*} [CommRing R] [Ring A] [Algebra R A] [Ring B] [Algebra R B]
  [AddCommGroup M] [Module R M] {dA : A →ₗ[R] A} {dB : B →ₗ[R] B} {GA GB : Type*} [Group GA]
  [Group GB] {Ag : GA → Submodule R A} {Bg : GB → Submodule R B} {S : Type*} [MulAction GA S]
  [MulAction GBᵐᵒᵖ S] {Mg : S → Submodule R M} {l : GA} {Mm : UngradedAInfinityBimodule dB dA M}

namespace IsGraded

/-- *Integer lifts of homogeneous bimultilinear families.* Let $`\varphi_A`, $`\varphi_B` and
{lean}`ψ` be an integer lift, with $`\varphi_A(l) = 1`, $`\psi(g \cdot s) = \psi(s) - \varphi_A(g)`
and $`\psi(op h \cdot s) = \psi(s) - \varphi_B(h)`, and let {lean}`c` be a degree with
$`\varphi_A(c) = 0`. A family {lean}`F` multilinear in {lean}`i` left inputs and {lean}`j` right
inputs, with values in the linear maps $`M \to M'`, which sends inputs of degrees
$`h_1, \ldots, h_i`, $`s` and $`g_1, \ldots, g_j` to the degree
$`(op (h_1 \cdots h_i))^{-1} \cdot (g_1 \cdots g_j)^{-1} \cdot l^m \cdot c^{-1} \cdot s` raises the
lifted degree by $`-m`. The operations of type $`AA` bimodules have $`c = 1` and $`m = i + j - 1`,
and the components of homogeneous morphisms $`m = i + j`. -/
private theorem apply_mem_coarsenGrading {M' : Type*} [AddCommGroup M'] [Module R M']
    {Mg' : S → Submodule R M'} {c : GA} (φA : GA →* Multiplicative ℤ)
    (φB : GB →* Multiplicative ℤ) (ψ : S → ℤ) (hl : φA l = Multiplicative.ofAdd 1)
    (hψA : ∀ (g : GA) (s : S), ψ (g • s) = ψ s - (φA g).toAdd)
    (hψB : ∀ (h : GB) (s : S), ψ (op h • s) = ψ s - (φB h).toAdd) (hc : φA c = 1) {i j : ℕ}
    (F : MultilinearMap (RingHom.id R) (fun _ : Fin i ↦ B)
      (MultilinearMap (RingHom.id R) (fun _ : Fin j ↦ A) (M →ₗ[R] M'))) (m : ℤ)
    (hF : ∀ (h : Fin i → GB) (g : Fin j → GA) (b : Fin i → B) (a : Fin j → A) (s : S) (x : M),
      (∀ k, b k ∈ Bg (h k)) → (∀ k, a k ∈ Ag (g k)) → x ∈ Mg s →
        F b a x ∈ Mg' ((op (List.ofFn h).prod)⁻¹ • (List.ofFn g).prod⁻¹ • l ^ m • c⁻¹ • s))
    {d : Fin i → ℤ} {b : Fin i → B} {p : ℤ} {x : M} {e : Fin j → ℤ} {a : Fin j → A}
    (hb : ∀ k, b k ∈ coarsenGrading Bg (fun h ↦ (φB h).toAdd) (d k))
    (hx : x ∈ coarsenGrading Mg ψ p)
    (ha : ∀ k, a k ∈ coarsenGrading Ag (fun g ↦ (φA g).toAdd) (e k)) :
    F b a x ∈ coarsenGrading Mg' ψ ((∑ k, d k) + p + (∑ k, e k) - m) := by
  -- The bimodule input: reduce to a homogeneous element `y` of a degree `s` over `p`.
  refine (coarsenGrading_le_iff (N := (coarsenGrading Mg' ψ _).comap (F b a))).2
    (fun s hs y hy ↦ ?_) hx
  rw [Submodule.mem_comap]
  -- The left inputs lie in the coarsened pieces; by multilinearity it suffices to treat
  -- homogeneous left inputs `b' k ∈ Bg (h k)`.
  refine ((LinearMap.applyₗ (R := R) y).comp (FunLike.evalLinearMap R
    (MultilinearMap (RingHom.id R) (fun _ : Fin j ↦ A) (M →ₗ[R] M')) a)).compMultilinearMap
      F |>.map_mem_of_mem_coarsenGrading hb fun h b' hh hbh ↦ ?_
  rw [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, FunLike.evalLinearMap_apply]
  -- Likewise for the right inputs: reduce to homogeneous right inputs `a' k ∈ Ag (g k)`.
  refine ((LinearMap.applyₗ (R := R) y).compMultilinearMap
    (F b')).map_mem_of_mem_coarsenGrading ha fun g a' hg hag ↦ ?_
  rw [LinearMap.compMultilinearMap_apply, LinearMap.applyₗ_apply_apply]
  convert le_coarsenGrading Mg' ψ _ (hF h g b' a' s y hbh hag hy) using 2
  -- The lift of `(op (h₁ ⋯ hᵢ))⁻¹ · (g₁ ⋯ gⱼ)⁻¹ · l^m · c⁻¹ · s` is
  -- `φ_B(h₁) + ⋯ + φ_B(hᵢ) + ψ(s) + φ_A(g₁) + ⋯ + φ_A(gⱼ) - m`.
  rw [← op_inv, hψB, hψA, hψA, hψA, ← hs, ← Finset.sum_congr rfl fun k _ ↦ hh k,
    ← Finset.sum_congr rfl fun k _ ↦ hg k]
  simp [hl, hc, map_list_prod, List.prod_ofFn, toAdd_prod]
  ring

/-- *A graded type $`AA` bimodule is integer graded by an integer lift of its grading.* Let
$`\varphi_A` and $`\varphi_B` be homomorphisms $`G_A \to \mathbb{Z}` and $`G_B \to \mathbb{Z}` with
$`\varphi_A(l) = 1`, and $`\psi : S \to \mathbb{Z}` a map with
$`\psi(g \cdot s) = \psi(s) - \varphi_A(g)` and $`\psi(op h \cdot s) = \psi(s) - \varphi_B(h)`. Then
the operation $`m_{i,1,j}` of a type $`AA` bimodule graded by {lean}`Mg` over {lean}`Bg` and
{lean}`Ag` has cohomological degree $`1 - i - j` for the lifted gradings, whose degree-$`k` pieces
are the sums of the pieces $`\operatorname{Bg}(h)` with $`\varphi_B(h) = k`, of the pieces
$`\operatorname{Ag}(g)` with $`\varphi_A(g) = k` and of the pieces $`\operatorname{Mg}(s)` with
$`\psi(s) = k`. -/
theorem isIntGraded_coarsenGrading (hMm : Mm.IsGraded Bg Ag Mg l) (φA : GA →* Multiplicative ℤ)
    (φB : GB →* Multiplicative ℤ) (ψ : S → ℤ) (hl : φA l = Multiplicative.ofAdd 1)
    (hψA : ∀ (g : GA) (s : S), ψ (g • s) = ψ s - (φA g).toAdd)
    (hψB : ∀ (h : GB) (s : S), ψ (op h • s) = ψ s - (φB h).toAdd) :
    Mm.IsIntGraded (coarsenGrading Bg fun h ↦ (φB h).toAdd)
      (coarsenGrading Ag fun g ↦ (φA g).toAdd) (coarsenGrading Mg ψ) :=
  isIntGraded_iff.2 fun i j _ _ _ _ _ _ hb hx ha ↦ by
    convert apply_mem_coarsenGrading φA φB ψ hl hψA hψB (map_one φA) (Mm.act i j)
      (((i + j : ℕ) : ℤ) - 1) (fun _ _ _ _ _ _ hb ha hx ↦ by
        simpa only [inv_one, one_smul] using hMm.act_mem hb ha hx) hb hx ha using 2
    push_cast
    ring

variable [CharP R 2] [DecidableEq S] {𝒜 : ℤ → Submodule R A} [SetLike.GradedMul 𝒜]
  [DirectSum.Decomposition 𝒜] {ℬ : ℤ → Submodule R B} [SetLike.GradedMul ℬ]
  [DirectSum.Decomposition ℬ]

/-- *The $`\mathbb{Z}`-cochain specialization of a graded type $`AA` bimodule*, in characteristic
two. Let $`\varphi_A : G_A \to \mathbb{Z}`, $`\varphi_B : G_B \to \mathbb{Z}` and
$`\psi : S \to \mathbb{Z}` be an integer lift of the grading of a type $`AA` bimodule $`{}_B M_A`
graded by {lean}`Mg` over {lean}`Bg` and {lean}`Ag`, with $`\varphi_A(l) = 1`,
$`\psi(g \cdot s) = \psi(s) - \varphi_A(g)` and $`\psi(op h \cdot s) = \psi(s) - \varphi_B(h)`. If
the gradings {lean}`𝒜` and {lean}`ℬ` of nonunital DG algebras {lean}`(A, dA)` and {lean}`(B, dB)`
are contained in the lifted gradings of the algebras,
$`\mathcal{A}(k) \subseteq \bigvee_{\varphi_A(g) = k} \operatorname{Ag}(g)` and
$`\mathcal{B}(k) \subseteq \bigvee_{\varphi_B(h) = k} \operatorname{Bg}(h)`, and {lean}`Mg` is an
internal direct sum, the bimodule is a $`\mathbb{Z}`-graded $`A_\infty` bimodule over the
$`A_\infty` algebras of {lean}`(B, dB)` and {lean}`(A, dA)`, graded by the lifted grading of the
bimodule and with the same operations
({forward}`TauCeti.UngradedAInfinityBimodule.IsGraded.toAInfinityBimodule_grading_piece`,
{forward}`TauCeti.UngradedAInfinityBimodule.IsGraded.toAInfinityBimodule_m`). -/
noncomputable def toAInfinityBimodule (hMm : Mm.IsGraded Bg Ag Mg l)
    (φA : GA →* Multiplicative ℤ) (φB : GB →* Multiplicative ℤ) (ψ : S → ℤ)
    (hl : φA l = Multiplicative.ofAdd 1)
    (hψA : ∀ (g : GA) (s : S), ψ (g • s) = ψ s - (φA g).toAdd)
    (hψB : ∀ (h : GB) (s : S), ψ (op h • s) = ψ s - (φB h).toAdd)
    (h𝒜 : IsNonUnitalDGAlgebra 𝒜 dA) (hℬ : IsNonUnitalDGAlgebra ℬ dB)
    (h𝒜A : ∀ k, 𝒜 k ≤ coarsenGrading Ag (fun g ↦ (φA g).toAdd) k)
    (hℬB : ∀ k, ℬ k ≤ coarsenGrading Bg (fun h ↦ (φB h).toAdd) k)
    (hM : DirectSum.IsInternal Mg) :
    AInfinityBimodule hℬ.toAInfinityAlgebra h𝒜.toAInfinityAlgebra M :=
  Mm.toAInfinityBimodule hℬ h𝒜 ((⟨Mg, hM⟩ : InternalGrading R M S).coarsen ψ) <| by
    rw [InternalGrading.coarsen_piece]
    exact (hMm.isIntGraded_coarsenGrading φA φB ψ hl hψA hψB).of_le hℬB h𝒜A

variable (hMm : Mm.IsGraded Bg Ag Mg l) (φA : GA →* Multiplicative ℤ)
  (φB : GB →* Multiplicative ℤ) (ψ : S → ℤ) (hl : φA l = Multiplicative.ofAdd 1)
  (hψA : ∀ (g : GA) (s : S), ψ (g • s) = ψ s - (φA g).toAdd)
  (hψB : ∀ (h : GB) (s : S), ψ (op h • s) = ψ s - (φB h).toAdd)
  (h𝒜 : IsNonUnitalDGAlgebra 𝒜 dA) (hℬ : IsNonUnitalDGAlgebra ℬ dB)
  (h𝒜A : ∀ k, 𝒜 k ≤ coarsenGrading Ag (fun g ↦ (φA g).toAdd) k)
  (hℬB : ∀ k, ℬ k ≤ coarsenGrading Bg (fun h ↦ (φB h).toAdd) k) (hM : DirectSum.IsInternal Mg)

/-- The degree-$`k` piece of the $`\mathbb{Z}`-cochain specialization of a graded type $`AA`
bimodule is the sum of the pieces $`\operatorname{Mg}(s)` with $`\psi(s) = k`. -/
@[simp]
theorem toAInfinityBimodule_grading_piece :
    (hMm.toAInfinityBimodule φA φB ψ hl hψA hψB h𝒜 hℬ h𝒜A hℬB hM).grading.piece =
      coarsenGrading Mg ψ := by
  rw [toAInfinityBimodule, toAInfinityBimodule_grading, InternalGrading.coarsen_piece]

/-- The operation $`m_{i,1,j}` of the $`\mathbb{Z}`-cochain specialization of a graded type $`AA`
bimodule is the operation $`m_{i,1,j}` of the type $`AA` bimodule. -/
@[simp]
theorem toAInfinityBimodule_m (i j : ℕ) (x : M) (b : Fin i → B) (a : Fin j → A) :
    (hMm.toAInfinityBimodule φA φB ψ hl hψA hψB h𝒜 hℬ h𝒜A hℬB hM).m i j x b a =
      Mm.act i j b a x := by
  rw [toAInfinityBimodule, UngradedAInfinityBimodule.toAInfinityBimodule_m]

/-- Forgetting the grading of the $`\mathbb{Z}`-cochain specialization of a graded type $`AA`
bimodule gives back the type $`AA` bimodule. -/
@[simp]
theorem toUngradedAInfinityBimodule_toAInfinityBimodule :
    (hMm.toAInfinityBimodule φA φB ψ hl hψA hψB h𝒜 hℬ h𝒜A hℬB hM).toUngradedAInfinityBimodule =
      Mm := by
  rw [toAInfinityBimodule,
    UngradedAInfinityBimodule.toUngradedAInfinityBimodule_toAInfinityBimodule]

end IsGraded

end UngradedAInfinityBimodule

namespace UngradedAInfinityBimoduleHom

variable {R A B M M' : Type*} [CommRing R] [Ring A] [Algebra R A] [Ring B] [Algebra R B]
  [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M'] {dA : A →ₗ[R] A}
  {dB : B →ₗ[R] B} {GA GB : Type*} [Group GA] [Group GB] {Ag : GA → Submodule R A}
  {Bg : GB → Submodule R B} {S : Type*} [MulAction GA S] [MulAction GBᵐᵒᵖ S]
  {Mg : S → Submodule R M} {Mg' : S → Submodule R M'} {l c : GA}
  {Mm : UngradedAInfinityBimodule dB dA M} {Mm' : UngradedAInfinityBimodule dB dA M'}
  {f : UngradedAInfinityBimoduleHom Mm Mm'}

namespace IsHomogeneous

/-- *A homogeneous morphism of graded type $`AA` bimodules is integer graded by an integer lift.*
Let $`\varphi_A : G_A \to \mathbb{Z}` and $`\varphi_B : G_B \to \mathbb{Z}` be homomorphisms with
$`\varphi_A(l) = 1`, and $`\psi : S \to \mathbb{Z}` a map with
$`\psi(g \cdot s) = \psi(s) - \varphi_A(g)` and $`\psi(op h \cdot s) = \psi(s) - \varphi_B(h)`. A
morphism homogeneous of a degree {lean}`c` with $`\varphi_A(c) = 0`, such as a homomorphism of
graded bimodules ($`c = 1`), has component $`f_{i,1,j}` of cohomological degree $`-i - j` for the
lifted gradings. -/
theorem isIntGraded_coarsenGrading (hf : f.IsHomogeneous Bg Ag Mg Mg' l c)
    (φA : GA →* Multiplicative ℤ) (φB : GB →* Multiplicative ℤ) (ψ : S → ℤ)
    (hl : φA l = Multiplicative.ofAdd 1)
    (hψA : ∀ (g : GA) (s : S), ψ (g • s) = ψ s - (φA g).toAdd)
    (hψB : ∀ (h : GB) (s : S), ψ (op h • s) = ψ s - (φB h).toAdd) (hc : φA c = 1) :
    f.IsIntGraded (coarsenGrading Bg fun h ↦ (φB h).toAdd)
      (coarsenGrading Ag fun g ↦ (φA g).toAdd) (coarsenGrading Mg ψ) (coarsenGrading Mg' ψ) :=
  isIntGraded_iff.2 fun i j _ _ _ _ _ _ hb hx ha ↦ by
    convert UngradedAInfinityBimodule.IsGraded.apply_mem_coarsenGrading φA φB ψ hl hψA hψB hc
      (f.map i j) (i + j : ℕ) (fun _ _ _ _ _ _ hb ha hx ↦ by
        simpa only [zpow_natCast] using hf.map_mem hb ha hx) hb hx ha using 2
    push_cast
    ring

variable [CharP R 2] [DecidableEq S] {𝒜 : ℤ → Submodule R A} [SetLike.GradedMul 𝒜]
  [DirectSum.Decomposition 𝒜] {ℬ : ℤ → Submodule R B} [SetLike.GradedMul ℬ]
  [DirectSum.Decomposition ℬ]

/-- *The $`\mathbb{Z}`-cochain specialization of a homogeneous morphism of graded type $`AA`
bimodules*, in characteristic two. Let $`\varphi_A`, $`\varphi_B` and {lean}`ψ` be an integer lift
of the gradings of two type $`AA` bimodules graded by {lean}`Mg` and {lean}`Mg'` over {lean}`Bg` and
{lean}`Ag`, under the hypotheses of
{name}`TauCeti.UngradedAInfinityBimodule.IsGraded.toAInfinityBimodule`. A morphism between them
homogeneous of a degree {lean}`c` with $`\varphi_A(c) = 0` is a morphism of their
$`\mathbb{Z}`-cochain specializations, with the same components
({forward}`TauCeti.UngradedAInfinityBimoduleHom.IsHomogeneous.component_toAInfinityBimoduleHom`). -/
noncomputable def toAInfinityBimoduleHom (hf : f.IsHomogeneous Bg Ag Mg Mg' l c)
    (hMm : Mm.IsGraded Bg Ag Mg l) (hMm' : Mm'.IsGraded Bg Ag Mg' l)
    (φA : GA →* Multiplicative ℤ) (φB : GB →* Multiplicative ℤ) (ψ : S → ℤ)
    (hl : φA l = Multiplicative.ofAdd 1)
    (hψA : ∀ (g : GA) (s : S), ψ (g • s) = ψ s - (φA g).toAdd)
    (hψB : ∀ (h : GB) (s : S), ψ (op h • s) = ψ s - (φB h).toAdd) (hc : φA c = 1)
    (h𝒜 : IsNonUnitalDGAlgebra 𝒜 dA) (hℬ : IsNonUnitalDGAlgebra ℬ dB)
    (h𝒜A : ∀ k, 𝒜 k ≤ coarsenGrading Ag (fun g ↦ (φA g).toAdd) k)
    (hℬB : ∀ k, ℬ k ≤ coarsenGrading Bg (fun h ↦ (φB h).toAdd) k)
    (hM : DirectSum.IsInternal Mg) (hM' : DirectSum.IsInternal Mg') :
    AInfinityBimoduleHom (hMm.toAInfinityBimodule φA φB ψ hl hψA hψB h𝒜 hℬ h𝒜A hℬB hM)
      (hMm'.toAInfinityBimodule φA φB ψ hl hψA hψB h𝒜 hℬ h𝒜A hℬB hM') :=
  f.toAInfinityBimoduleHom hℬ h𝒜 _ _ <| by
    rw [InternalGrading.coarsen_piece, InternalGrading.coarsen_piece]
    exact (hf.isIntGraded_coarsenGrading φA φB ψ hl hψA hψB hc).of_le hℬB h𝒜A

variable (hf : f.IsHomogeneous Bg Ag Mg Mg' l c) (hMm : Mm.IsGraded Bg Ag Mg l)
  (hMm' : Mm'.IsGraded Bg Ag Mg' l) (φA : GA →* Multiplicative ℤ)
  (φB : GB →* Multiplicative ℤ) (ψ : S → ℤ) (hl : φA l = Multiplicative.ofAdd 1)
  (hψA : ∀ (g : GA) (s : S), ψ (g • s) = ψ s - (φA g).toAdd)
  (hψB : ∀ (h : GB) (s : S), ψ (op h • s) = ψ s - (φB h).toAdd) (hc : φA c = 1)
  (h𝒜 : IsNonUnitalDGAlgebra 𝒜 dA) (hℬ : IsNonUnitalDGAlgebra ℬ dB)
  (h𝒜A : ∀ k, 𝒜 k ≤ coarsenGrading Ag (fun g ↦ (φA g).toAdd) k)
  (hℬB : ∀ k, ℬ k ≤ coarsenGrading Bg (fun h ↦ (φB h).toAdd) k) (hM : DirectSum.IsInternal Mg)
  (hM' : DirectSum.IsInternal Mg')

/-- The component of the $`\mathbb{Z}`-cochain specialization of a homogeneous morphism of graded
type $`AA` bimodules, with {lean}`i` left and {lean}`j` right inputs, is the component $`f_{i,1,j}`
of the morphism. -/
@[simp]
theorem component_toAInfinityBimoduleHom (i j : ℕ) (x : M) (b : Fin i → B) (a : Fin j → A) :
    (hf.toAInfinityBimoduleHom hMm hMm' φA φB ψ hl hψA hψB hc h𝒜 hℬ h𝒜A hℬB hM hM').component
        i j x b a = f.map i j b a x :=
  UngradedAInfinityBimoduleHom.component_toAInfinityBimoduleHom ..

end IsHomogeneous

namespace Homotopy.IsHomogeneous

variable {g : UngradedAInfinityBimoduleHom Mm Mm'} {H : Homotopy f g}

/-- *A homogeneous homotopy of graded type $`AA` bimodules is integer graded by an integer lift.*
For an integer lift $`\varphi_A`, $`\varphi_B`, {lean}`ψ` as in
{name}`TauCeti.UngradedAInfinityBimoduleHom.IsHomogeneous.isIntGraded_coarsenGrading`, a homotopy
homogeneous for a degree {lean}`c` with $`\varphi_A(c) = 0` has component $`h_{i,1,j}` of
cohomological degree $`-i - j - 1` for the lifted gradings. -/
theorem isIntGraded_coarsenGrading (hH : H.IsHomogeneous Bg Ag Mg Mg' l c)
    (φA : GA →* Multiplicative ℤ) (φB : GB →* Multiplicative ℤ) (ψ : S → ℤ)
    (hl : φA l = Multiplicative.ofAdd 1)
    (hψA : ∀ (g : GA) (s : S), ψ (g • s) = ψ s - (φA g).toAdd)
    (hψB : ∀ (h : GB) (s : S), ψ (op h • s) = ψ s - (φB h).toAdd) (hc : φA c = 1) :
    H.IsIntGraded (coarsenGrading Bg fun h ↦ (φB h).toAdd)
      (coarsenGrading Ag fun g ↦ (φA g).toAdd) (coarsenGrading Mg ψ) (coarsenGrading Mg' ψ) :=
  Homotopy.isIntGraded_iff.2 fun i j _ _ _ _ _ _ hb hx ha ↦ by
    convert UngradedAInfinityBimodule.IsGraded.apply_mem_coarsenGrading φA φB ψ hl hψA hψB hc
      (H.map i j) (i + j + 1 : ℕ) (fun _ _ _ _ _ _ hb ha hx ↦ by
        simpa only [zpow_natCast] using hH.map_mem hb ha hx) hb hx ha using 2
    push_cast
    ring

variable [CharP R 2] [DecidableEq S] {𝒜 : ℤ → Submodule R A} [SetLike.GradedMul 𝒜]
  [DirectSum.Decomposition 𝒜] {ℬ : ℤ → Submodule R B} [SetLike.GradedMul ℬ]
  [DirectSum.Decomposition ℬ]

/-- *The $`\mathbb{Z}`-cochain specialization of a homogeneous homotopy of graded type $`AA`
bimodules*, in characteristic two. Under the hypotheses of
{name}`TauCeti.UngradedAInfinityBimoduleHom.IsHomogeneous.toAInfinityBimoduleHom`, a homotopy
between two morphisms homogeneous of a degree {lean}`c` with $`\varphi_A(c) = 0`, itself homogeneous
for {lean}`c`, is a homotopy between their $`\mathbb{Z}`-cochain specializations, with the same
components
({forward}`TauCeti.UngradedAInfinityBimoduleHom.Homotopy.IsHomogeneous.component_toGradedHomotopy`).
-/
noncomputable def toGradedHomotopy (hH : H.IsHomogeneous Bg Ag Mg Mg' l c)
    (hf : f.IsHomogeneous Bg Ag Mg Mg' l c) (hg : g.IsHomogeneous Bg Ag Mg Mg' l c)
    (hMm : Mm.IsGraded Bg Ag Mg l) (hMm' : Mm'.IsGraded Bg Ag Mg' l)
    (φA : GA →* Multiplicative ℤ) (φB : GB →* Multiplicative ℤ) (ψ : S → ℤ)
    (hl : φA l = Multiplicative.ofAdd 1)
    (hψA : ∀ (g : GA) (s : S), ψ (g • s) = ψ s - (φA g).toAdd)
    (hψB : ∀ (h : GB) (s : S), ψ (op h • s) = ψ s - (φB h).toAdd) (hc : φA c = 1)
    (h𝒜 : IsNonUnitalDGAlgebra 𝒜 dA) (hℬ : IsNonUnitalDGAlgebra ℬ dB)
    (h𝒜A : ∀ k, 𝒜 k ≤ coarsenGrading Ag (fun g ↦ (φA g).toAdd) k)
    (hℬB : ∀ k, ℬ k ≤ coarsenGrading Bg (fun h ↦ (φB h).toAdd) k)
    (hM : DirectSum.IsInternal Mg) (hM' : DirectSum.IsInternal Mg') :
    AInfinityBimoduleHom.Homotopy
      (hf.toAInfinityBimoduleHom hMm hMm' φA φB ψ hl hψA hψB hc h𝒜 hℬ h𝒜A hℬB hM hM')
      (hg.toAInfinityBimoduleHom hMm hMm' φA φB ψ hl hψA hψB hc h𝒜 hℬ h𝒜A hℬB hM hM') :=
  H.toGradedHomotopy hℬ h𝒜 _ _ _ _ <| by
    rw [InternalGrading.coarsen_piece, InternalGrading.coarsen_piece]
    exact (hH.isIntGraded_coarsenGrading φA φB ψ hl hψA hψB hc).of_le hℬB h𝒜A

variable (hH : H.IsHomogeneous Bg Ag Mg Mg' l c) (hf : f.IsHomogeneous Bg Ag Mg Mg' l c)
  (hg : g.IsHomogeneous Bg Ag Mg Mg' l c) (hMm : Mm.IsGraded Bg Ag Mg l)
  (hMm' : Mm'.IsGraded Bg Ag Mg' l) (φA : GA →* Multiplicative ℤ)
  (φB : GB →* Multiplicative ℤ) (ψ : S → ℤ) (hl : φA l = Multiplicative.ofAdd 1)
  (hψA : ∀ (g : GA) (s : S), ψ (g • s) = ψ s - (φA g).toAdd)
  (hψB : ∀ (h : GB) (s : S), ψ (op h • s) = ψ s - (φB h).toAdd) (hc : φA c = 1)
  (h𝒜 : IsNonUnitalDGAlgebra 𝒜 dA) (hℬ : IsNonUnitalDGAlgebra ℬ dB)
  (h𝒜A : ∀ k, 𝒜 k ≤ coarsenGrading Ag (fun g ↦ (φA g).toAdd) k)
  (hℬB : ∀ k, ℬ k ≤ coarsenGrading Bg (fun h ↦ (φB h).toAdd) k) (hM : DirectSum.IsInternal Mg)
  (hM' : DirectSum.IsInternal Mg')

/-- The component of the $`\mathbb{Z}`-cochain specialization of a homogeneous homotopy of graded
type $`AA` bimodules, with {lean}`i` left and {lean}`j` right inputs, is the component $`h_{i,1,j}`
of the homotopy. -/
@[simp]
theorem component_toGradedHomotopy (i j : ℕ) (x : M) (b : Fin i → B) (a : Fin j → A) :
    (hH.toGradedHomotopy hf hg hMm hMm' φA φB ψ hl hψA hψB hc h𝒜 hℬ h𝒜A hℬB hM
        hM').component i j x b a = H.map i j b a x :=
  UngradedAInfinityBimoduleHom.Homotopy.component_toGradedHomotopy ..

end Homotopy.IsHomogeneous

end UngradedAInfinityBimoduleHom

end TauCeti
