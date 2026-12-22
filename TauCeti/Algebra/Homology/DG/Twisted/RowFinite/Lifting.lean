/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Twisted.RowFinite.Equivalence
public import TauCeti.Algebra.Module.GradedModule.Internal
import TauCeti.LinearAlgebra.Finsupp.LinearCombination
import TauCeti.Order.WellFounded.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Lifting maps out of semi-free row-finite twisted modules along quasi-isomorphisms

Let $`m` be a row-finite twisting cocycle on a graded set of generators $`(P, \operatorname{ind})`
which is *semi-free*: the relation $`y \in \operatorname{support}(m(x))`, saying that $`y` occurs in
the row of $`x`, is well-founded. Its free differential graded left module $`K_m = P \to_0 A` is
then built by attaching the generators along this relation, each along a cycle in the span of the
earlier ones. This holds for instance when $`m` is one-sided, $`m(x, y) = 0` whenever
$`\operatorname{ind}(x) \le \operatorname{ind}(y)`, with generator indices bounded below
({name}`TauCeti.RowFiniteTwistingCocycle.wellFounded_mem_support`). Maps out of $`K_m` can then be
built one generator at a time. This file proves that such modules are *K-projective* and
*cofibrant*, and that lifts are unique up to homotopy:

* {forward}`TauCeti.RowFiniteTwistingCocycle.exists_lift_homotopy`: every degree-preserving chain
  map $`g : K_m \to N'` lifts, up to homotopy, along a quasi-isomorphism $`\varphi : N \to N'` of DG
  left modules. That is, there are a degree-preserving chain map $`\hat{g} : K_m \to N` and a
  homotopy $`H` of degree $`-1` with
  $`g - \varphi \circ \hat{g} = \operatorname{dN}' \circ H + H \circ D`.
* {forward}`TauCeti.RowFiniteTwistingCocycle.exists_nullHomotopy`: every chain map from $`K_m` to an
  acyclic DG left module is null-homotopic.
* {forward}`TauCeti.RowFiniteTwistingCocycle.exists_lift`: every chain map $`K_m \to N'` lifts
  strictly along a surjective quasi-isomorphism $`N \to N'`.
* {forward}`TauCeti.RowFiniteTwistingCocycle.exists_homotopy_of_homotopy_comp`: two chain maps
  $`g_0 g_1 : K_m \to N` with $`\varphi \circ g_0` homotopic to $`\varphi \circ g_1` are homotopic.

The quasi-isomorphism hypothesis is the elementwise statement that the mapping cone of $`\varphi` is
acyclic: every relative cycle $`(c, w)`, with $`\operatorname{dN}(c) = 0` and
$`\varphi(c) = \operatorname{dN}'(w)`, is a relative boundary
$`(\operatorname{dN}(u), \varphi(u) + \operatorname{dN}'(v))`. For right modules this is
{name (scope := "TauCeti.Algebra.Homology.DG.Module.Right.QuasiIso")}`TauCeti.DGRightModuleHom.isQuasiIso_iff_forall_exists`.

A map out of the free module is given by the images of the generators, through
{name}`Finsupp.linearCombination`, and a map of degree $`-1` by the signed extension
{name}`TauCeti.rowFiniteSignedMap` of the images of the generators, which carries the Koszul sign of
the coefficient. Both are determined by their values on generators: the chain map law and the
homotopy law hold on a vector as soon as they hold on the generators in its support
({name}`TauCeti.linearCombination_rowFiniteTwistedDifferential_of_forall_mem_support` and
{name}`TauCeti.linearCombination_eq_add_rowFiniteSignedMap_of_forall_mem_support`).

The lifts and homotopies choose the images of the generators by well-founded recursion along the row
relation ({name}`WellFounded.exists_forall_of_forall_exists`). At a generator $`x` the earlier
choices already make the image of its row $`m(x)` into a relative cycle of $`\varphi`, and a
homogeneous relative boundary bounding it gives the next choice
({name}`TauCeti.IsDGLeftModule.exists_mem_of_forall_exists`).

Applied to two semi-free resolutions $`\varepsilon : K_{mP} \to N` and
$`\varepsilon' : K_{mQ} \to N` of the same module, the lifting properties give continuation cocycles
in both directions ({forward}`TauCeti.exists_rowFiniteContinuationCocycle_homotopy`). Such lifts are
unique: two continuation cocycles out of a semi-free $`mP` whose composites with $`\varepsilon'` are
homotopic are joined by a parametrized cocycle
({forward}`TauCeti.RowFiniteContinuationCocycle.nonempty_rowFiniteParametrizedCocycle_of_homotopy`),
and homotopies compose along continuation cocycles
({forward}`TauCeti.RowFiniteContinuationCocycle.differential_add_rowFiniteSignedMap_comp`).
Composing the lifts in both directions gives homotopies joining both composites to the identity: the
cocycles are homologous, compatibly with $`\varepsilon` and $`\varepsilon'`
({forward}`TauCeti.exists_rowFiniteHomologous_homotopy`). In fact every continuation cocycle $`\nu`
from $`mP` to $`mQ` with $`\varepsilon' \circ \nu` homotopic to $`\varepsilon` is part of such a
homology
({forward}`TauCeti.RowFiniteContinuationCocycle.exists_rowFiniteHomologous_ν_eq_of_homotopy`),
however it was obtained. So when the generators of the two resolutions share a universe (both can be
relabelled along {lean}`Equiv.ulift.symm` into $`\operatorname{Type}(\max(uP, uQ))` with
{name}`TauCeti.RowFiniteHomologous.reindex`), for every DG right module $`M` the twisted complexes
$`M \otimes_A K_{mP}` and $`M \otimes_A K_{mQ}` are homotopy equivalent
({name}`TauCeti.RowFiniteHomologous.homotopyEquiv`), which is the independence of the derived tensor
product $`M \otimes^L_A N` from the semi-free resolution used to compute it. In particular a
continuation cocycle which is a quasi-isomorphism is itself a homotopy equivalence
({forward}`TauCeti.RowFiniteContinuationCocycle.exists_rowFiniteHomologous_ν_eq`).

## Pairs of resolutions

All of this holds relative to a sub-resolution. Let $`S` be a set of generators closed under the row
relation, so that the vectors carried by $`S` form a semi-free submodule of $`K_m`, and let
$`N_0 \subseteq N` and $`N_0' \subseteq N'` be homogeneous submodules between which $`\varphi` is
again a quasi-isomorphism. Then the lift and the homotopy can be chosen to send $`S` into $`N_0` and
$`N_0'` as soon as $`g` sends $`S` into $`N_0'`
({forward}`TauCeti.RowFiniteTwistingCocycle.exists_lift_homotopy_generators_rel`), and the homotopy
between two lifts can be chosen to send $`S` into $`N_0`
({forward}`TauCeti.RowFiniteTwistingCocycle.exists_homotopy_of_homotopy_comp_rel`): in the
recursion, the row of a generator in $`S` only involves generators in $`S`, whose earlier choices
lie in the submodules, so the relative cycle to be bounded lies there too. The absolute statements
are the case where $`S` is empty and the submodules are everything.

For two semi-free resolutions $`\varepsilon : K_{mP} \to N` and $`\varepsilon' : K_{mQ} \to N` whose
generators in $`S` and $`T` span semi-free resolutions of the same submodule $`N_0 \subseteq N`, the
homology between $`mP` and $`mQ` can therefore be chosen to restrict, generator by generator, to the
two sub-resolutions: its continuation cocycles carry $`S` and $`T` to vectors carried by $`T` and
$`S`, its homotopies carry $`S` and $`T` to vectors carried by $`S` and $`T`, and the homotopy from
$`\varepsilon' \circ \nu` to $`\varepsilon` sends $`S` into $`N_0`
({forward}`TauCeti.exists_rowFiniteHomologous_homotopy_rel`). This compares two compatible choices
of resolutions of a pair $`N_0 \subseteq N`, such as the semi-free models of the chains on the paths
ending in a subcomplex and in the whole complex, by homotopies under the inclusions.

## References

* E. H. Brown, _Twisted tensor products, I_, Ann. of Math. (2) 69 (1959), 223–246.
* B. Keller, _Deriving DG categories_, Ann. Sci. École Norm. Sup. (4) 27 (1994), Section 3.
* Y. Félix, S. Halperin, J.-C. Thomas, _Rational Homotopy Theory_, GTM 205, Springer, 2001,
  Chapter 6 (semifree modules and the lifting lemma), Proposition 6.4.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapters 3--4.
-/

public section

open Finsupp

namespace TauCeti

universe uR uA uN uN' uP uQ

variable {R : Type uR} {A : Type uA} [CommRing R] [Ring A] [Algebra R A]
  {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {d : A →ₗ[R] A} {hA : IsDGAlgebra 𝒜 d}
  {N : Type uN} [AddCommGroup N] [Module R N] [Module A N] [IsScalarTower R A N]
  {𝒩 : ℤ → Submodule R N} [SetLike.GradedSMul 𝒜 𝒩] [DirectSum.Decomposition 𝒩]
  {dN : N →ₗ[R] N}
  {N' : Type uN'} [AddCommGroup N'] [Module R N'] [Module A N'] [IsScalarTower R A N']
  {𝒩' : ℤ → Submodule R N'} [SetLike.GradedSMul 𝒜 𝒩'] [DirectSum.Decomposition 𝒩']
  {dN' : N' →ₗ[R] N'}

namespace RowFiniteTwistingCocycle

/-! ### Lifting along quasi-isomorphisms -/

section Lifting

variable {P : Type uP} {ind : P → ℤ} (m : RowFiniteTwistingCocycle 𝒜 d P ind)
  (hm : WellFounded fun y x ↦ y ∈ (m.m x).support)
  (hN : IsDGLeftModule hA 𝒩 dN) (hN' : IsDGLeftModule hA 𝒩' dN')
  {φ : N →ₗ[A] N'} (hφ : LinearMap.IsHomogeneous φ 𝒩 𝒩' 0)
  (hφd : ∀ y, φ (dN y) = dN' (φ y))
  (hrel : ∀ c w, dN c = 0 → φ c = dN' w → ∃ u v, dN u = c ∧ φ u + dN' v = w)
  {g : P → N'} (hg : ∀ x, g x ∈ 𝒩' (-ind x))
  (hgd : ∀ x, linearCombination A g (m.m x) = dN' (g x))

include hN hN' hφ hrel in
/-- A homogeneous relative cycle $`(c, w)` of {lean}`φ` is the relative boundary of homogeneous
elements, which lie in {lean}`N₀` and {lean}`N₀'` whenever {lean}`p` holds, provided {lean}`c` and
{lean}`w` do. This is the step of the recursions below, at a generator inside ({lean}`p` true) or
outside ({lean}`p` false) the subset. -/
private theorem exists_relative_boundary_of_imp {N₀ : Submodule A N} {N₀' : Submodule A N'}
    (hN₀ : DirectSum.SetLike.IsHomogeneous 𝒩 N₀) (hN₀' : DirectSum.SetLike.IsHomogeneous 𝒩' N₀')
    (hrel₀ : ∀ c w, c ∈ N₀ → w ∈ N₀' → dN c = 0 → φ c = dN' w →
      ∃ u v, u ∈ N₀ ∧ v ∈ N₀' ∧ dN u = c ∧ φ u + dN' v = w)
    {p : Prop} {n : ℤ} {c : N} {w : N'} (hc : c ∈ 𝒩 n) (hw : w ∈ 𝒩' (n - 1)) (hdc : dN c = 0)
    (hcw : φ c = dN' w) (hc₀ : p → c ∈ N₀) (hw₀ : p → w ∈ N₀') :
    ∃ u v, u ∈ 𝒩 (n - 1) ∧ v ∈ 𝒩' (n - 1 - 1) ∧ dN u = c ∧ φ u + dN' v = w ∧
      (p → u ∈ N₀ ∧ v ∈ N₀') := by
  by_cases hp : p
  · obtain ⟨u, v, hu, hu₀, hv, hv₀, huv⟩ := hN.exists_mem_of_forall_exists_of_isHomogeneous hN' hφ
      hN₀ hN₀' hrel₀ hc (hc₀ hp) hw (hw₀ hp) hdc hcw
    exact ⟨u, v, hu, hv, huv.1, huv.2, fun _ ↦ ⟨hu₀, hv₀⟩⟩
  · obtain ⟨u, v, hu, hv, huv⟩ := hN.exists_mem_of_forall_exists hN' hφ hrel hc hw hdc hcw
    exact ⟨u, v, hu, hv, huv.1, huv.2, fun h ↦ absurd h hp⟩

include hm hN hN' hφ hrel hg hgd in
/-- *Relative lifting along quasi-isomorphisms, on the generators.* Let {name}`m` be semi-free, and
let $`\varphi : N \to N'` be a degree-preserving {lean}`A`-linear map whose relative cycles are
relative boundaries. Let {lean}`S` be a set of generators closed under the row relation, and
$`N_0 \subseteq N`, $`N_0' \subseteq N'` homogeneous submodules such that the relative cycles
$`(c, w)` of {lean}`φ` with $`c \in N_0` and $`w \in N_0'` are relative boundaries
$`(\operatorname{dN}(u), \varphi(u) + \operatorname{dN}'(v))` with $`u \in N_0` and $`v \in N_0'`:
the restriction of {lean}`φ` to $`N_0 \to N_0'` is a quasi-isomorphism too. Then a degree-preserving
chain map $`g : K_m \to N'` sending the generators in {lean}`S` into {lean}`N₀'` lifts up to
homotopy along {lean}`φ`, through a lift {forward_lean}`ĝ` and a homotopy $`k`, of degree $`-1`,
which send the generators in {lean}`S` into {lean}`N₀` and {lean}`N₀'`. So the lift of {lean}`g`
restricts to a lift of its restriction to the submodule spanned by {lean}`S`. -/
theorem exists_lift_homotopy_generators_rel {S : Set P}
    (hS : ∀ x ∈ S, ∀ y ∈ (m.m x).support, y ∈ S) {N₀ : Submodule A N} {N₀' : Submodule A N'}
    (hN₀ : DirectSum.SetLike.IsHomogeneous 𝒩 N₀) (hN₀' : DirectSum.SetLike.IsHomogeneous 𝒩' N₀')
    (hrel₀ : ∀ c w, c ∈ N₀ → w ∈ N₀' → dN c = 0 → φ c = dN' w →
      ∃ u v, u ∈ N₀ ∧ v ∈ N₀' ∧ dN u = c ∧ φ u + dN' v = w)
    (hgS : ∀ x ∈ S, g x ∈ N₀') :
    ∃ (ĝ : P → N) (k : P → N'), (∀ x, ĝ x ∈ 𝒩 (-ind x)) ∧ (∀ x, k x ∈ 𝒩' (-ind x - 1)) ∧
      (∀ x, linearCombination A ĝ (m.m x) = dN (ĝ x)) ∧
      (∀ x, g x - φ (ĝ x) = dN' (k x) + rowFiniteSignedMap (𝒜 := 𝒜) k (m.m x)) ∧
      ∀ x ∈ S, ĝ x ∈ N₀ ∧ k x ∈ N₀' := by
  classical
  -- An admissible pair of images at `x`, given the earlier images.
  let V : (P → N × N') → P → N × N' → Prop := fun F x v ↦
    v.1 ∈ 𝒩 (-ind x) ∧ v.2 ∈ 𝒩' (-ind x - 1) ∧
      linearCombination A (Prod.fst ∘ F) (m.m x) = dN v.1 ∧
      g x - φ v.1 = dN' v.2 + rowFiniteSignedMap (𝒜 := 𝒜) (Prod.snd ∘ F) (m.m x) ∧
      (x ∈ S → v.1 ∈ N₀ ∧ v.2 ∈ N₀')
  suffices hGex : ∃ G : P → N × N', ∀ x, V G x (G x) by
    obtain ⟨G, hG⟩ := hGex
    exact ⟨Prod.fst ∘ G, Prod.snd ∘ G, fun x ↦ (hG x).1, fun x ↦ (hG x).2.1,
      fun x ↦ (hG x).2.2.1, fun x ↦ (hG x).2.2.2.1, fun x hx ↦ (hG x).2.2.2.2 hx⟩
  refine hm.exists_forall_of_forall_exists V ?_ ?_
  · -- Admissibility only depends on the images of the generators in the row.
    rintro x v F F' hc ⟨h₁, h₂, h₃, h₄, h₅⟩
    refine ⟨h₁, h₂, ?_, ?_, h₅⟩
    · rw [← h₃, linearCombination_apply, linearCombination_apply]
      exact Finsupp.sum_congr fun y hy ↦ by simp [hc y hy]
    · rw [h₄, rowFiniteSignedMap_congr (h' := Prod.snd ∘ F') fun y hy ↦ by simp [hc y hy]]
  · -- The image of the row is a relative cycle, and a bounding relative boundary is admissible.
    intro x F hval
    have hrow := m.m_mem_rowFiniteTotalGrading x
    have hc : linearCombination A (Prod.fst ∘ F) (m.m x) ∈ 𝒩 (1 - ind x) := by
      simpa using linearCombination_mem_of_forall_mem_support (j := 0) hrow fun y hy ↦ by
        simpa using (hval y hy).1
    have hw : g x - rowFiniteSignedMap (𝒜 := 𝒜) (Prod.snd ∘ F) (m.m x) ∈ 𝒩' (1 - ind x - 1) := by
      refine sub_mem (by simpa using hg x) ?_
      convert rowFiniteSignedMap_mem_of_forall_mem_support (h := Prod.snd ∘ F) (j := -1) hrow
        fun y hy ↦ by
          rw [Function.comp_apply]
          convert (hval y hy).2.1 using 2
          ring
      ring
    have hdc : dN (linearCombination A (Prod.fst ∘ F) (m.m x)) = 0 := by
      rw [← linearCombination_rowFiniteTwistedDifferential_of_forall_mem_support hN m.m
        fun y hy ↦ (hval y hy).2.2.1, m.differential_row x, map_zero]
    have hcw : φ (linearCombination A (Prod.fst ∘ F) (m.m x)) =
        dN' (g x - rowFiniteSignedMap (𝒜 := 𝒜) (Prod.snd ∘ F) (m.m x)) := by
      have key := linearCombination_eq_add_rowFiniteSignedMap_of_forall_mem_support hN' m.m
        (e := fun y ↦ g y - φ (F y).1) (k := Prod.snd ∘ F) fun y hy ↦ (hval y hy).2.2.2.1
      rw [m.differential_row x, map_zero, add_zero] at key
      simp only [linearCombination_apply, smul_sub, sum_sub] at key
      rw [map_sub, ← key, ← hgd x, linearCombination_apply, linearCombination_apply,
        map_finsuppSum]
      simp
    -- A homogeneous relative boundary, in `N₀` and `N₀'` when `x ∈ S`: then the earlier images
    -- of the row lie in `N₀` and `N₀'`, since `S` is closed under the row relation.
    obtain ⟨u, v, hu, hv, hdu, huv, huv₀⟩ := exists_relative_boundary_of_imp hN hN' hφ hrel hN₀
      hN₀' hrel₀ (p := x ∈ S) hc hw hdc hcw
      (fun hxS ↦ Submodule.linearCombination_mem_of_forall_mem_support _ fun y hy ↦
        ((hval y hy).2.2.2.2 (hS x hxS y hy)).1)
      (fun hxS ↦ sub_mem (hgS x hxS) (rowFiniteSignedMap_mem_submodule_of_forall_mem_support
        fun y hy ↦ ((hval y hy).2.2.2.2 (hS x hxS y hy)).2))
    refine ⟨(u, v), by simpa using hu, by simpa [sub_sub] using hv, hdu.symm, ?_, huv₀⟩
    rw [eq_sub_iff_add_eq] at huv
    rw [← huv]
    abel

include hm hN hN' hφ hrel hg hgd in
/-- The lift up to homotopy of {forward}`exists_lift_homotopy`, with the chain map law and the
homotopy law stated on the generators: the case of {name}`exists_lift_homotopy_generators_rel` with
no generators. -/
private theorem exists_lift_homotopy_generators :
    ∃ (ĝ : P → N) (k : P → N'), (∀ x, ĝ x ∈ 𝒩 (-ind x)) ∧ (∀ x, k x ∈ 𝒩' (-ind x - 1)) ∧
      (∀ x, linearCombination A ĝ (m.m x) = dN (ĝ x)) ∧
      ∀ x, g x - φ (ĝ x) = dN' (k x) + rowFiniteSignedMap (𝒜 := 𝒜) k (m.m x) := by
  obtain ⟨ĝ, k, hĝ, hk, hĝd, hgk, -⟩ := m.exists_lift_homotopy_generators_rel hm hN hN' hφ hrel hg
    hgd (S := ∅) (fun _ h ↦ h.elim) (N₀ := ⊤) (N₀' := ⊤) (fun _ _ _ ↦ Submodule.mem_top)
    (fun _ _ _ ↦ Submodule.mem_top) (fun c w _ _ hdc hcw ↦ by
      obtain ⟨u, v, huv⟩ := hrel c w hdc hcw
      exact ⟨u, v, Submodule.mem_top, Submodule.mem_top, huv⟩) fun _ h ↦ h.elim
  exact ⟨ĝ, k, hĝ, hk, hĝd, hgk⟩

include hm hN hN' hφ hrel hg hgd in
/-- *Semi-free modules are K-projective: lifting along quasi-isomorphisms up to homotopy.* Let
{name}`m` be semi-free, the relation $`y \in \operatorname{support}(m(x))` being well-founded, and
let $`\varphi : N \to N'` be a degree-preserving {lean}`A`-linear map whose relative cycles are
relative boundaries: every $`(c, w)` with $`\operatorname{dN}(c) = 0` and
$`\varphi(c) = \operatorname{dN}'(w)` is
$`(\operatorname{dN}(u), \varphi(u) + \operatorname{dN}'(v))`. For a morphism of DG left modules
this says that {lean}`φ` is a quasi-isomorphism. Then every degree-preserving chain map
$`g : K_m \to N'`, given by the images of the generators, lifts up to homotopy along {lean}`φ`:
there are a degree-preserving chain map $`\hat{g} : K_m \to N` and a homotopy $`H` of degree $`-1`,
the signed extension of $`k`, with
$`g - \varphi \circ \hat{g} = \operatorname{dN}' \circ H + H \circ D`. -/
theorem exists_lift_homotopy :
    ∃ (ĝ : P → N) (k : P → N'), (∀ x, ĝ x ∈ 𝒩 (-ind x)) ∧ (∀ x, k x ∈ 𝒩' (-ind x - 1)) ∧
      (∀ f, linearCombination A ĝ (rowFiniteTwistedDifferential (𝒜 := 𝒜) (d := d) m.m f) =
        dN (linearCombination A ĝ f)) ∧
      ∀ f, linearCombination A g f - φ (linearCombination A ĝ f) =
        dN' (rowFiniteSignedMap (𝒜 := 𝒜) k f) +
          rowFiniteSignedMap (𝒜 := 𝒜) k (rowFiniteTwistedDifferential (𝒜 := 𝒜) (d := d) m.m f) := by
  obtain ⟨ĝ, k, hĝ, hk, hĝd, hgk⟩ := exists_lift_homotopy_generators m hm hN hN' hφ hrel hg hgd
  refine ⟨ĝ, k, hĝ, hk, linearCombination_rowFiniteTwistedDifferential hN m.m hĝd, fun f ↦ ?_⟩
  rw [← linearCombination_eq_add_rowFiniteSignedMap hN' m.m (e := fun y ↦ g y - φ (ĝ y)) hgk f]
  simp [linearCombination_apply, smul_sub, sum_sub, map_finsuppSum]

include hm hN in
/-- *Semi-free modules are K-projective: maps into acyclic modules are null-homotopic.* Let
{name}`m` be semi-free, and let {lean}`N` be an acyclic DG left module: every cycle is a boundary.
Then every degree-preserving chain map $`g : K_m \to N` is null-homotopic:
$`g = \operatorname{dN} \circ H + H \circ D` for the signed extension $`H` of some $`k` of degree
$`-1`. -/
theorem exists_nullHomotopy (hacyc : ∀ c, dN c = 0 → ∃ u, dN u = c) {g : P → N}
    (hg : ∀ x, g x ∈ 𝒩 (-ind x)) (hgd : ∀ x, linearCombination A g (m.m x) = dN (g x)) :
    ∃ k : P → N, (∀ x, k x ∈ 𝒩 (-ind x - 1)) ∧
      ∀ f, linearCombination A g f = dN (rowFiniteSignedMap (𝒜 := 𝒜) k f) +
        rowFiniteSignedMap (𝒜 := 𝒜) k (rowFiniteTwistedDifferential (𝒜 := 𝒜) (d := d) m.m f) := by
  obtain ⟨_, k, _, hk, _, hgk⟩ := exists_lift_homotopy m hm hN hN
    (LinearMap.isHomogeneous_zero 𝒩 𝒩 0) (φ := 0)
    (fun c w hc hw ↦ by
      obtain ⟨u, hu⟩ := hacyc c hc
      obtain ⟨v, hv⟩ := hacyc w (by simpa using hw.symm)
      exact ⟨u, v, hu, by simpa using hv⟩) hg hgd
  exact ⟨k, hk, fun f ↦ by simpa using hgk f⟩

include hm hN hN' hφ hφd hrel hg hgd in
/-- *Semi-free modules are cofibrant: strict lifting along surjective quasi-isomorphisms.* Let
{name}`m` be semi-free, and let $`\varphi : N \to N'` be a surjective degree-preserving
quasi-isomorphism of DG left modules. Then every degree-preserving chain map $`g : K_m \to N'`
factors through {lean}`φ` as a degree-preserving chain map $`\hat{g} : K_m \to N`. -/
theorem exists_lift (hφs : Function.Surjective φ) :
    ∃ ĝ : P → N, (∀ x, ĝ x ∈ 𝒩 (-ind x)) ∧
      (∀ f, linearCombination A ĝ (rowFiniteTwistedDifferential (𝒜 := 𝒜) (d := d) m.m f) =
        dN (linearCombination A ĝ f)) ∧
      ∀ f, φ (linearCombination A ĝ f) = linearCombination A g f := by
  classical
  obtain ⟨ĝ, k, hĝ, hk, hĝd, hgk⟩ := exists_lift_homotopy m hm hN hN' hφ hrel hg hgd
  -- Lift the homotopy to `N`, in the same degrees.
  have hlift (x : P) : ∃ l : N, l ∈ 𝒩 (-ind x - 1) ∧ φ l = k x := by
    obtain ⟨l, hl⟩ := hφs (k x)
    refine ⟨DirectSum.decompose 𝒩 l (-ind x - 1), SetLike.coe_mem _, ?_⟩
    rw [hφ.map_decompose, add_zero, hl, DirectSum.decompose_of_mem_same _ (hk x)]
  choose l hl hφl using hlift
  have hφk : φ ∘ l = k := funext hφl
  -- Correct the lift by the null-homotopic map `dN ∘ L + L ∘ D`, where `L` lifts the homotopy.
  let e (x : P) : N := dN (l x) + rowFiniteSignedMap (𝒜 := 𝒜) l (m.m x)
  have he (f : P →₀ A) : linearCombination A e f = dN (rowFiniteSignedMap (𝒜 := 𝒜) l f) +
      rowFiniteSignedMap (𝒜 := 𝒜) l (rowFiniteTwistedDifferential (𝒜 := 𝒜) (d := d) m.m f) :=
    linearCombination_eq_add_rowFiniteSignedMap hN m.m (fun _ ↦ rfl) f
  have hsum (f : P →₀ A) :
      linearCombination A (ĝ + e) f = linearCombination A ĝ f + linearCombination A e f := by
    simp [linearCombination_apply, smul_add, sum_add]
  have hφS (f : P →₀ A) :
      φ (rowFiniteSignedMap (𝒜 := 𝒜) l f) = rowFiniteSignedMap (𝒜 := 𝒜) k f := by
    rw [LinearMap.map_rowFiniteSignedMap, hφk]
  refine ⟨ĝ + e, fun x ↦ add_mem (hĝ x) (add_mem ?_ ?_), fun f ↦ ?_, fun f ↦ ?_⟩
  · convert hN.isHomogeneous.map_mem (hl x) using 2
    ring
  · convert rowFiniteSignedMap_mem_of_mem_rowFiniteTotalGrading (j := -1)
      (fun y ↦ by convert hl y using 2; ring) (m.m_mem_rowFiniteTotalGrading x) using 2
    ring
  · rw [hsum, hsum, hĝd, he, he, m.differential_sq_zero hA, map_zero, add_zero]
    simp only [map_add, hN.sq_zero, zero_add]
  · rw [hsum, map_add, he, map_add, hφd, hφS, hφS, ← hgk f]
    abel

include hm hN hN' hφ hrel in
/-- *Relative uniqueness of lifts up to homotopy.* Let {name}`m` be semi-free, and let
$`\varphi : N \to N'` be a degree-preserving {lean}`A`-linear map whose relative cycles are relative
boundaries, also between homogeneous submodules $`N_0 \subseteq N` and $`N_0' \subseteq N'`. Let
{lean}`S` be a set of generators closed under the row relation. If two chain maps
$`g_0 g_1 : K_m \to N`, sending the generators in {lean}`S` into {lean}`N₀`, become homotopic after
composing with {lean}`φ`, through a homotopy {lean}`k` sending them into {lean}`N₀'`, then they are
homotopic through a homotopy sending them into {lean}`N₀`. -/
theorem exists_homotopy_of_homotopy_comp_rel {S : Set P}
    (hS : ∀ x ∈ S, ∀ y ∈ (m.m x).support, y ∈ S) {N₀ : Submodule A N} {N₀' : Submodule A N'}
    (hN₀ : DirectSum.SetLike.IsHomogeneous 𝒩 N₀) (hN₀' : DirectSum.SetLike.IsHomogeneous 𝒩' N₀')
    (hrel₀ : ∀ c w, c ∈ N₀ → w ∈ N₀' → dN c = 0 → φ c = dN' w →
      ∃ u v, u ∈ N₀ ∧ v ∈ N₀' ∧ dN u = c ∧ φ u + dN' v = w)
    {g₀ g₁ : P → N} (hg₀ : ∀ x, g₀ x ∈ 𝒩 (-ind x)) (hg₁ : ∀ x, g₁ x ∈ 𝒩 (-ind x))
    (hg₀d : ∀ x, linearCombination A g₀ (m.m x) = dN (g₀ x))
    (hg₁d : ∀ x, linearCombination A g₁ (m.m x) = dN (g₁ x))
    (hg₀S : ∀ x ∈ S, g₀ x ∈ N₀) (hg₁S : ∀ x ∈ S, g₁ x ∈ N₀)
    {k : P → N'} (hk : ∀ x, k x ∈ 𝒩' (-ind x - 1)) (hkS : ∀ x ∈ S, k x ∈ N₀')
    (hkd : ∀ x, dN' (k x) + rowFiniteSignedMap (𝒜 := 𝒜) k (m.m x) = φ (g₁ x) - φ (g₀ x)) :
    ∃ h : P → N, (∀ x, h x ∈ 𝒩 (-ind x - 1)) ∧
      (∀ x, dN (h x) + rowFiniteSignedMap (𝒜 := 𝒜) h (m.m x) = g₁ x - g₀ x) ∧
      ∀ x ∈ S, h x ∈ N₀ := by
  classical
  -- An admissible pair at `x`: the homotopy `h x`, together with a second-order homotopy `l x`
  -- from `k` to `φ ∘ h`, given the earlier choices.
  let V : (P → N × N') → P → N × N' → Prop := fun F x v ↦
    v.1 ∈ 𝒩 (-ind x - 1) ∧ v.2 ∈ 𝒩' (-ind x - 1 - 1) ∧
      dN v.1 + rowFiniteSignedMap (𝒜 := 𝒜) (Prod.fst ∘ F) (m.m x) = g₁ x - g₀ x ∧
      k x - φ v.1 = dN' v.2 - linearCombination A (Prod.snd ∘ F) (m.m x) ∧
      (x ∈ S → v.1 ∈ N₀ ∧ v.2 ∈ N₀')
  suffices hGex : ∃ G : P → N × N', ∀ x, V G x (G x) by
    obtain ⟨G, hG⟩ := hGex
    exact ⟨Prod.fst ∘ G, fun x ↦ (hG x).1, fun x ↦ (hG x).2.2.1, fun x hx ↦ ((hG x).2.2.2.2 hx).1⟩
  refine hm.exists_forall_of_forall_exists V ?_ ?_
  · -- Admissibility only depends on the choices at the generators in the row.
    rintro x v F F' hc ⟨h₁, h₂, h₃, h₄, h₅⟩
    refine ⟨h₁, h₂, ?_, ?_, h₅⟩
    · rw [← h₃, rowFiniteSignedMap_congr (h' := Prod.fst ∘ F) fun y hy ↦ by simp [hc y hy]]
    · rw [h₄, linearCombination_apply, linearCombination_apply]
      congr 1
      exact Finsupp.sum_congr fun y hy ↦ by simp [hc y hy]
  · intro x F hval
    have hrow := m.m_mem_rowFiniteTotalGrading x
    -- The relative cycle `(c, w)` of `φ` at `x`.
    have hc : g₁ x - g₀ x - rowFiniteSignedMap (𝒜 := 𝒜) (Prod.fst ∘ F) (m.m x) ∈ 𝒩 (-ind x) := by
      refine sub_mem (sub_mem (hg₁ x) (hg₀ x)) ?_
      convert rowFiniteSignedMap_mem_of_forall_mem_support (h := Prod.fst ∘ F) (j := -1) hrow
        fun y hy ↦ by
          rw [Function.comp_apply]
          convert (hval y hy).1 using 2
          ring
      ring
    have hw : k x + linearCombination A (Prod.snd ∘ F) (m.m x) ∈ 𝒩' (-ind x - 1) := by
      refine add_mem (hk x) ?_
      convert linearCombination_mem_of_forall_mem_support (g := Prod.snd ∘ F) (j := -1 - 1) hrow
        fun y hy ↦ by
          rw [Function.comp_apply]
          convert (hval y hy).2.1 using 2
          ring
      ring
    -- The homotopy relation on the row of `x`, from the earlier choices.
    have hH := linearCombination_eq_add_rowFiniteSignedMap_of_forall_mem_support hN m.m
      (e := fun y ↦ g₁ y - g₀ y) (k := Prod.fst ∘ F) (f := m.m x)
      fun y hy ↦ ((hval y hy).2.2.1).symm
    rw [m.differential_row x, map_zero, add_zero] at hH
    -- The second-order relation on the row of `x`, from the earlier choices.
    have hL := rowFiniteSignedMap_eq_of_forall_mem_support hN' m.m
      (θ := k - φ ∘ (Prod.fst ∘ F)) (l := Prod.snd ∘ F) (f := m.m x) fun y hy ↦ by
        simpa using (hval y hy).2.2.2.1
    rw [m.differential_row x, map_zero, sub_zero, rowFiniteSignedMap_sub, LinearMap.sub_apply,
      ← LinearMap.map_rowFiniteSignedMap] at hL
    have hdc : dN (g₁ x - g₀ x - rowFiniteSignedMap (𝒜 := 𝒜) (Prod.fst ∘ F) (m.m x)) = 0 := by
      rw [map_sub, map_sub, ← hH, ← hg₀d, ← hg₁d]
      simp [linearCombination_apply, smul_sub, sum_sub]
    have hcw : φ (g₁ x - g₀ x - rowFiniteSignedMap (𝒜 := 𝒜) (Prod.fst ∘ F) (m.m x)) =
        dN' (k x + linearCombination A (Prod.snd ∘ F) (m.m x)) := by
      rw [map_add, ← hL, map_sub, map_sub, ← hkd x]
      abel
    -- A homogeneous relative boundary, in `N₀` and `N₀'` when `x ∈ S`: then the earlier choices
    -- on the row lie in `N₀` and `N₀'`, since `S` is closed under the row relation.
    obtain ⟨u, v, hu, hv, hdu, huv, huv₀⟩ := exists_relative_boundary_of_imp hN hN' hφ hrel hN₀
      hN₀' hrel₀ (p := x ∈ S) (n := -ind x) hc (by simpa using hw) hdc hcw
      (fun hxS ↦ sub_mem (sub_mem (hg₁S x hxS) (hg₀S x hxS))
        (rowFiniteSignedMap_mem_submodule_of_forall_mem_support fun y hy ↦
          ((hval y hy).2.2.2.2 (hS x hxS y hy)).1))
      (fun hxS ↦ add_mem (hkS x hxS) (Submodule.linearCombination_mem_of_forall_mem_support _
        fun y hy ↦ ((hval y hy).2.2.2.2 (hS x hxS y hy)).2))
    refine ⟨(u, v), hu, hv, ?_, ?_, huv₀⟩
    · simp only
      rw [hdu]
      abel
    · calc k x - φ u
          = k x + linearCombination A (Prod.snd ∘ F) (m.m x) - φ u -
              linearCombination A (Prod.snd ∘ F) (m.m x) := by abel
        _ = φ u + dN' v - φ u - linearCombination A (Prod.snd ∘ F) (m.m x) := by rw [huv]
        _ = dN' v - linearCombination A (Prod.snd ∘ F) (m.m x) := by abel

include hm hN hN' hφ hrel in
/-- *Uniqueness of lifts up to homotopy.* Let {name}`m` be semi-free, the relation
$`y \in \operatorname{support}(m(x))` being well-founded, and let $`\varphi : N \to N'` be a
degree-preserving {lean}`A`-linear map whose relative cycles are relative boundaries. If two chain
maps $`g_0 g_1 : K_m \to N` become homotopic after composing with {lean}`φ`, through a homotopy
{lean}`k` with $`\operatorname{dN}'(k(x)) + k(m(x)) = \varphi(g_1(x)) - \varphi(g_0(x))`, then they
are homotopic. -/
theorem exists_homotopy_of_homotopy_comp {g₀ g₁ : P → N} (hg₀ : ∀ x, g₀ x ∈ 𝒩 (-ind x))
    (hg₁ : ∀ x, g₁ x ∈ 𝒩 (-ind x))
    (hg₀d : ∀ x, linearCombination A g₀ (m.m x) = dN (g₀ x))
    (hg₁d : ∀ x, linearCombination A g₁ (m.m x) = dN (g₁ x))
    {k : P → N'} (hk : ∀ x, k x ∈ 𝒩' (-ind x - 1))
    (hkd : ∀ x, dN' (k x) + rowFiniteSignedMap (𝒜 := 𝒜) k (m.m x) = φ (g₁ x) - φ (g₀ x)) :
    ∃ h : P → N, (∀ x, h x ∈ 𝒩 (-ind x - 1)) ∧
      ∀ x, dN (h x) + rowFiniteSignedMap (𝒜 := 𝒜) h (m.m x) = g₁ x - g₀ x := by
  obtain ⟨h, hh, hhd, -⟩ := m.exists_homotopy_of_homotopy_comp_rel hm hN hN' hφ hrel (S := ∅)
    (fun _ h ↦ h.elim) (N₀ := ⊤) (N₀' := ⊤) (fun _ _ _ ↦ Submodule.mem_top)
    (fun _ _ _ ↦ Submodule.mem_top) (fun c w _ _ hdc hcw ↦ by
      obtain ⟨u, v, huv⟩ := hrel c w hdc hcw
      exact ⟨u, v, Submodule.mem_top, Submodule.mem_top, huv⟩) hg₀ hg₁ hg₀d hg₁d
    (fun _ h ↦ h.elim) (fun _ h ↦ h.elim) hk (fun _ h ↦ h.elim) hkd
  exact ⟨h, hh, hhd⟩

end Lifting

end RowFiniteTwistingCocycle

/-! ### Semi-free resolutions are unique up to homotopy -/

section Homologous

variable {P : Type uP} {indP : P → ℤ} {mP : RowFiniteTwistingCocycle 𝒜 d P indP}

section Continuation

variable {Q : Type uQ} {indQ : Q → ℤ} {mQ : RowFiniteTwistingCocycle 𝒜 d Q indQ}

omit [IsScalarTower R A N] [SetLike.GradedSMul 𝒜 𝒩] [DirectSum.Decomposition 𝒩] in
/-- A map whose relative cycles are relative boundaries has the same property between the vectors
carried by all generators and the whole target: the absolute case of the relative statements. -/
private theorem rel_supported_univ_top {ε' : Q → N}
    (hε'rel : ∀ c w, rowFiniteTwistedDifferential (𝒜 := 𝒜) (d := d) mQ.m c = 0 →
      linearCombination A ε' c = dN w →
        ∃ u v, rowFiniteTwistedDifferential (𝒜 := 𝒜) (d := d) mQ.m u = c ∧
          linearCombination A ε' u + dN v = w) :
    ∀ c w, c ∈ supported A A (Set.univ : Set Q) → w ∈ (⊤ : Submodule A N) →
      rowFiniteTwistedDifferential (𝒜 := 𝒜) (d := d) mQ.m c = 0 →
      linearCombination A ε' c = dN w →
        ∃ u v, u ∈ supported A A (Set.univ : Set Q) ∧ v ∈ (⊤ : Submodule A N) ∧
          rowFiniteTwistedDifferential (𝒜 := 𝒜) (d := d) mQ.m u = c ∧
          linearCombination A ε' u + dN v = w := fun c w _ _ hdc hcw ↦ by
  obtain ⟨u, v, huv⟩ := hε'rel c w hdc hcw
  exact ⟨u, v, by simp [supported_univ], Submodule.mem_top, huv⟩

/-- *Relative lifting between semi-free resolutions.* Let {lean}`mP` be semi-free, with well-founded
row relation, and let $`\varepsilon : K_{mP} \to N` and $`\varepsilon' : K_{mQ} \to N` be chain maps
to a DG left module, where the relative cycles of {lean}`ε'` are relative boundaries. Let {lean}`S`
be a set of generators of {lean}`mP` closed under its row relation, {lean}`T` a set of generators of
{lean}`mQ`, and $`N_0 \subseteq N` a homogeneous submodule, such that {lean}`ε` sends {lean}`S` into
{lean}`N₀` and the restriction of {lean}`ε'` to the vectors carried by {lean}`T`, with values in
{lean}`N₀`, is a quasi-isomorphism: its relative cycles are relative boundaries carried by {lean}`T`
and {lean}`N₀`. Then {lean}`ε` lifts up to homotopy along {lean}`ε'` compatibly with these: there
are a continuation cocycle $`\nu` from {lean}`mP` to {lean}`mQ` and a homotopy $`k`, of degree $`-1`
and given on the generators, from $`\varepsilon' \circ \nu` to {lean}`ε`, with $`\nu x` carried by
{lean}`T` and $`k x \in N_0` for every $`x \in S`. -/
theorem exists_rowFiniteContinuationCocycle_homotopy_rel
    (hmP : WellFounded fun y x ↦ y ∈ (mP.m x).support)
    (hN : IsDGLeftModule hA 𝒩 dN) {ε : P → N} {ε' : Q → N}
    (hε : ∀ x, ε x ∈ 𝒩 (-indP x)) (hε' : ∀ y, ε' y ∈ 𝒩 (-indQ y))
    (hεd : ∀ x, linearCombination A ε (mP.m x) = dN (ε x))
    (hε'rel : ∀ c w, rowFiniteTwistedDifferential (𝒜 := 𝒜) (d := d) mQ.m c = 0 →
      linearCombination A ε' c = dN w →
        ∃ u v, rowFiniteTwistedDifferential (𝒜 := 𝒜) (d := d) mQ.m u = c ∧
          linearCombination A ε' u + dN v = w)
    {S : Set P} {T : Set Q} (hS : ∀ x ∈ S, ∀ y ∈ (mP.m x).support, y ∈ S)
    {N₀ : Submodule A N} (hN₀ : DirectSum.SetLike.IsHomogeneous 𝒩 N₀) (hεS : ∀ x ∈ S, ε x ∈ N₀)
    (hε'rel₀ : ∀ c w, c ∈ supported A A T → w ∈ N₀ →
      rowFiniteTwistedDifferential (𝒜 := 𝒜) (d := d) mQ.m c = 0 →
      linearCombination A ε' c = dN w →
        ∃ u v, u ∈ supported A A T ∧ v ∈ N₀ ∧
          rowFiniteTwistedDifferential (𝒜 := 𝒜) (d := d) mQ.m u = c ∧
          linearCombination A ε' u + dN v = w) :
    ∃ (ν : RowFiniteContinuationCocycle mP mQ) (k : P → N), (∀ x, k x ∈ 𝒩 (-indP x - 1)) ∧
      (∀ x, dN (k x) + rowFiniteSignedMap (𝒜 := 𝒜) k (mP.m x) =
        ε x - linearCombination A ε' (ν.ν x)) ∧
      ∀ x ∈ S, ν.ν x ∈ supported A A T ∧ k x ∈ N₀ := by
  obtain ⟨ν, k, hν, hk, hνd, hkd, hνkS⟩ := mP.exists_lift_homotopy_generators_rel hmP
    (mQ.isDGLeftModule_rowFiniteTwistedDifferential hA) hN
    (isHomogeneous_linearCombination hε') hε'rel hε hεd hS
    (isHomogeneous_supported 𝒜 indQ T) hN₀ hε'rel₀ hεS
  exact ⟨.ofTotalGrading ν hν hνd, k, hk, fun x ↦ by
    rw [RowFiniteContinuationCocycle.ofTotalGrading_ν]
    exact (hkd x).symm, by simpa only [RowFiniteContinuationCocycle.ofTotalGrading_ν] using hνkS⟩

/-- *Lifting between semi-free resolutions.* Let {lean}`mP` be semi-free, with well-founded row
relation, and let $`\varepsilon : K_{mP} \to N` and $`\varepsilon' : K_{mQ} \to N` be chain maps to
a DG left module, where the relative cycles of {lean}`ε'` are relative boundaries. Then {lean}`ε`
lifts up to homotopy along {lean}`ε'`: there are a continuation cocycle $`\nu` from {lean}`mP` to
{lean}`mQ` and a homotopy $`k`, of degree $`-1` and given on the generators, from
$`\varepsilon' \circ \nu` to {lean}`ε`. -/
theorem exists_rowFiniteContinuationCocycle_homotopy
    (hmP : WellFounded fun y x ↦ y ∈ (mP.m x).support)
    (hN : IsDGLeftModule hA 𝒩 dN) {ε : P → N} {ε' : Q → N}
    (hε : ∀ x, ε x ∈ 𝒩 (-indP x)) (hε' : ∀ y, ε' y ∈ 𝒩 (-indQ y))
    (hεd : ∀ x, linearCombination A ε (mP.m x) = dN (ε x))
    (hε'rel : ∀ c w, rowFiniteTwistedDifferential (𝒜 := 𝒜) (d := d) mQ.m c = 0 →
      linearCombination A ε' c = dN w →
        ∃ u v, rowFiniteTwistedDifferential (𝒜 := 𝒜) (d := d) mQ.m u = c ∧
          linearCombination A ε' u + dN v = w) :
    ∃ (ν : RowFiniteContinuationCocycle mP mQ) (k : P → N), (∀ x, k x ∈ 𝒩 (-indP x - 1)) ∧
      ∀ x, dN (k x) + rowFiniteSignedMap (𝒜 := 𝒜) k (mP.m x) =
        ε x - linearCombination A ε' (ν.ν x) := by
  obtain ⟨ν, k, hk, hkd, -⟩ := exists_rowFiniteContinuationCocycle_homotopy_rel hmP hN hε hε' hεd
    hε'rel (S := ∅) (T := Set.univ) (fun _ h ↦ h.elim) (N₀ := ⊤) (fun _ _ _ ↦ Submodule.mem_top)
    (fun _ h ↦ h.elim) (rel_supported_univ_top hε'rel)
  exact ⟨ν, k, hk, hkd⟩

/-- *Relative uniqueness of lifts out of a semi-free module.* Let {lean}`mP` be semi-free, with
well-founded row relation, and let $`\varepsilon' : K_{mQ} \to N` be a chain map to a DG left module
whose relative cycles are relative boundaries, also between the vectors carried by a set {lean}`T`
of generators of {lean}`mQ` and a homogeneous submodule $`N_0 \subseteq N`. Let {lean}`S` be a set
of generators of {lean}`mP` closed under its row relation. Two continuation cocycles {lean}`ν₀` and
{lean}`ν₁` from {lean}`mP` to {lean}`mQ`, carrying the generators in {lean}`S` to vectors carried by
{lean}`T`, whose composites with {lean}`ε'` are homotopic through a homotopy {lean}`k` sending
{lean}`S` into {lean}`N₀`, are joined by a parametrized cocycle carrying the generators in {lean}`S`
to vectors carried by {lean}`T`. -/
theorem RowFiniteContinuationCocycle.exists_rowFiniteParametrizedCocycle_of_homotopy_rel
    (hmP : WellFounded fun y x ↦ y ∈ (mP.m x).support)
    (hN : IsDGLeftModule hA 𝒩 dN) {ε' : Q → N} (hε' : ∀ y, ε' y ∈ 𝒩 (-indQ y))
    (hε'rel : ∀ c w, rowFiniteTwistedDifferential (𝒜 := 𝒜) (d := d) mQ.m c = 0 →
      linearCombination A ε' c = dN w →
        ∃ u v, rowFiniteTwistedDifferential (𝒜 := 𝒜) (d := d) mQ.m u = c ∧
          linearCombination A ε' u + dN v = w)
    {S : Set P} {T : Set Q} (hS : ∀ x ∈ S, ∀ y ∈ (mP.m x).support, y ∈ S)
    {N₀ : Submodule A N} (hN₀ : DirectSum.SetLike.IsHomogeneous 𝒩 N₀)
    (hε'rel₀ : ∀ c w, c ∈ supported A A T → w ∈ N₀ →
      rowFiniteTwistedDifferential (𝒜 := 𝒜) (d := d) mQ.m c = 0 →
      linearCombination A ε' c = dN w →
        ∃ u v, u ∈ supported A A T ∧ v ∈ N₀ ∧
          rowFiniteTwistedDifferential (𝒜 := 𝒜) (d := d) mQ.m u = c ∧
          linearCombination A ε' u + dN v = w)
    (ν₀ ν₁ : RowFiniteContinuationCocycle mP mQ) (hν₀S : ∀ x ∈ S, ν₀.ν x ∈ supported A A T)
    (hν₁S : ∀ x ∈ S, ν₁.ν x ∈ supported A A T) {k : P → N} (hk : ∀ x, k x ∈ 𝒩 (-indP x - 1))
    (hkS : ∀ x ∈ S, k x ∈ N₀)
    (hkd : ∀ x, dN (k x) + rowFiniteSignedMap (𝒜 := 𝒜) k (mP.m x) =
      linearCombination A ε' (ν₁.ν x) - linearCombination A ε' (ν₀.ν x)) :
    ∃ H : RowFiniteParametrizedCocycle ν₀ ν₁, ∀ x ∈ S, H.h x ∈ supported A A T := by
  obtain ⟨h, hh, hhd, hhS⟩ := mP.exists_homotopy_of_homotopy_comp_rel hmP
    (mQ.isDGLeftModule_rowFiniteTwistedDifferential hA) hN
    (isHomogeneous_linearCombination hε') hε'rel hS (isHomogeneous_supported 𝒜 indQ T) hN₀
    hε'rel₀ ν₀.ν_mem_rowFiniteTotalGrading ν₁.ν_mem_rowFiniteTotalGrading
    (fun x ↦ (ν₀.continuation x).symm) (fun x ↦ (ν₁.continuation x).symm) hν₀S hν₁S hk hkS hkd
  exact ⟨.ofTotalGrading h hh hhd, by simpa only [RowFiniteParametrizedCocycle.ofTotalGrading_h]
    using hhS⟩

/-- *Lifts out of a semi-free module are unique up to homotopy.* Let {lean}`mP` be semi-free, with
well-founded row relation, and let $`\varepsilon' : K_{mQ} \to N` be a chain map to a DG left module
whose relative cycles are relative boundaries. Two continuation cocycles {lean}`ν₀` and {lean}`ν₁`
from {lean}`mP` to {lean}`mQ` whose composites with {lean}`ε'` are homotopic, through a homotopy
{lean}`k` of degree $`-1` given on the generators, are joined by a parametrized cocycle. In
particular two lifts of the same chain map $`K_{mP} \to N` along {lean}`ε'`, as produced by
{name}`TauCeti.exists_rowFiniteContinuationCocycle_homotopy`, are. -/
theorem RowFiniteContinuationCocycle.nonempty_rowFiniteParametrizedCocycle_of_homotopy
    (hmP : WellFounded fun y x ↦ y ∈ (mP.m x).support)
    (hN : IsDGLeftModule hA 𝒩 dN) {ε' : Q → N} (hε' : ∀ y, ε' y ∈ 𝒩 (-indQ y))
    (hε'rel : ∀ c w, rowFiniteTwistedDifferential (𝒜 := 𝒜) (d := d) mQ.m c = 0 →
      linearCombination A ε' c = dN w →
        ∃ u v, rowFiniteTwistedDifferential (𝒜 := 𝒜) (d := d) mQ.m u = c ∧
          linearCombination A ε' u + dN v = w)
    (ν₀ ν₁ : RowFiniteContinuationCocycle mP mQ) {k : P → N} (hk : ∀ x, k x ∈ 𝒩 (-indP x - 1))
    (hkd : ∀ x, dN (k x) + rowFiniteSignedMap (𝒜 := 𝒜) k (mP.m x) =
      linearCombination A ε' (ν₁.ν x) - linearCombination A ε' (ν₀.ν x)) :
    Nonempty (RowFiniteParametrizedCocycle ν₀ ν₁) :=
  let ⟨H, _⟩ := ν₀.exists_rowFiniteParametrizedCocycle_of_homotopy_rel hmP hN hε' hε'rel
    (S := ∅) (T := Set.univ) (fun _ h ↦ h.elim) (N₀ := ⊤) (fun _ _ _ ↦ Submodule.mem_top)
    (rel_supported_univ_top hε'rel) ν₁ (fun _ h ↦ h.elim) (fun _ h ↦ h.elim) hk (fun _ h ↦ h.elim)
    hkd
  ⟨H⟩

/-- *Homotopies compose along continuation cocycles.* Let {lean}`εP`, {lean}`εQ` and {lean}`εS` send
the generators of three free modules to a DG left module, let {lean}`ν` be a continuation cocycle
from {lean}`mP` to {lean}`mQ` and {lean}`μ` one from {lean}`mQ` to {lean}`mS`, and let {lean}`k` be
a homotopy from $`\varepsilon_Q \circ \nu` to {lean}`εP` and {lean}`l` one from
$`\varepsilon_S \circ \mu` to {lean}`εQ`, both of degree $`-1` and given on the generators. Then
{lean}`k` plus the signed extension of {lean}`l` along the rows of {lean}`ν`,
$`x \mapsto k x + \sum_y \pm \nu_{x,y} l y`, is a homotopy from
$`\varepsilon_S \circ (\mu \circ \nu)` to {lean}`εP`. -/
theorem RowFiniteContinuationCocycle.differential_add_rowFiniteSignedMap_comp
    {S : Type*} {indS : S → ℤ} {mS : RowFiniteTwistingCocycle 𝒜 d S indS}
    (hN : IsDGLeftModule hA 𝒩 dN) {εP : P → N} {εQ : Q → N} {εS : S → N}
    (ν : RowFiniteContinuationCocycle mP mQ) (μ : RowFiniteContinuationCocycle mQ mS)
    {k : P → N} {l : Q → N}
    (hkd : ∀ x, dN (k x) + rowFiniteSignedMap (𝒜 := 𝒜) k (mP.m x) =
      εP x - linearCombination A εQ (ν.ν x))
    (hld : ∀ y, dN (l y) + rowFiniteSignedMap (𝒜 := 𝒜) l (mQ.m y) =
      εQ y - linearCombination A εS (μ.ν y)) (x : P) :
    dN (k x + rowFiniteSignedMap (𝒜 := 𝒜) l (ν.ν x)) +
        rowFiniteSignedMap (𝒜 := 𝒜) (fun x ↦ k x + rowFiniteSignedMap (𝒜 := 𝒜) l (ν.ν x))
          (mP.m x) =
      εP x - linearCombination A εS ((ν.comp μ hA).ν x) := by
  -- The homotopy `l`, extended to the row of `ν` at `x`, through the continuation equation of `ν`.
  have hl := linearCombination_eq_add_rowFiniteSignedMap hN mQ.m
    (e := fun y ↦ εQ y - linearCombination A εS (μ.ν y)) (fun y ↦ (hld y).symm) (ν.ν x)
  rw [ν.continuation x, ← rowFiniteSignedMap_linearCombination] at hl
  have hsub : linearCombination A (fun y ↦ εQ y - linearCombination A εS (μ.ν y)) (ν.ν x) =
      linearCombination A εQ (ν.ν x) - linearCombination A εS ((ν.comp μ hA).ν x) := by
    rw [comp_ν, linearCombination_linearCombination]
    simp [linearCombination_apply, smul_sub, sum_sub]
  have hadd := rowFiniteSignedMap_add (𝒜 := 𝒜) k fun x ↦ rowFiniteSignedMap (𝒜 := 𝒜) l (ν.ν x)
  simp only [Pi.add_def] at hadd
  rw [map_add, hadd, LinearMap.add_apply, ← sub_add_sub_cancel (εP x)
    (linearCombination A εQ (ν.ν x)), ← hsub, hl, ← hkd x]
  abel

/-- Two lifts between semi-free resolutions {lean}`ε` and {lean}`ε'`, in opposite directions,
compose to a continuation cocycle homotopic to the identity of the target of the second; relative to
sets of generators {lean}`S` and {lean}`T` closed under the row relations and a homogeneous
submodule {lean}`N₀`, through which the lifts and homotopies factor, so does the homotopy. -/
private theorem exists_rowFiniteParametrizedCocycle_refl_comp_rel
    (hmQ : WellFounded fun y x ↦ y ∈ (mQ.m x).support)
    (hN : IsDGLeftModule hA 𝒩 dN) {ε : P → N} {ε' : Q → N} (hε' : ∀ y, ε' y ∈ 𝒩 (-indQ y))
    (hε'rel : ∀ c w, rowFiniteTwistedDifferential (𝒜 := 𝒜) (d := d) mQ.m c = 0 →
      linearCombination A ε' c = dN w →
        ∃ u v, rowFiniteTwistedDifferential (𝒜 := 𝒜) (d := d) mQ.m u = c ∧
          linearCombination A ε' u + dN v = w)
    {S : Set P} {T : Set Q} (hT : ∀ y ∈ T, ∀ z ∈ (mQ.m y).support, z ∈ T)
    {N₀ : Submodule A N} (hN₀ : DirectSum.SetLike.IsHomogeneous 𝒩 N₀)
    (hε'rel₀ : ∀ c w, c ∈ supported A A T → w ∈ N₀ →
      rowFiniteTwistedDifferential (𝒜 := 𝒜) (d := d) mQ.m c = 0 →
      linearCombination A ε' c = dN w →
        ∃ u v, u ∈ supported A A T ∧ v ∈ N₀ ∧
          rowFiniteTwistedDifferential (𝒜 := 𝒜) (d := d) mQ.m u = c ∧
          linearCombination A ε' u + dN v = w)
    (ν : RowFiniteContinuationCocycle mP mQ) (ν' : RowFiniteContinuationCocycle mQ mP)
    (hνS : ∀ x ∈ S, ν.ν x ∈ supported A A T) (hν'T : ∀ y ∈ T, ν'.ν y ∈ supported A A S)
    {k : P → N} (hk : ∀ x, k x ∈ 𝒩 (-indP x - 1)) (hkS : ∀ x ∈ S, k x ∈ N₀)
    (hkd : ∀ x, dN (k x) + rowFiniteSignedMap (𝒜 := 𝒜) k (mP.m x) =
      ε x - linearCombination A ε' (ν.ν x))
    {k' : Q → N} (hk' : ∀ y, k' y ∈ 𝒩 (-indQ y - 1)) (hk'T : ∀ y ∈ T, k' y ∈ N₀)
    (hk'd : ∀ y, dN (k' y) + rowFiniteSignedMap (𝒜 := 𝒜) k' (mQ.m y) =
      ε' y - linearCombination A ε (ν'.ν y)) :
    ∃ H : RowFiniteParametrizedCocycle (RowFiniteContinuationCocycle.refl mQ hA) (ν'.comp ν hA),
      ∀ y ∈ T, H.h y ∈ supported A A T := by
  -- `k' + k ∘ ν'` is a homotopy from `ε' ∘ (ν ∘ ν')` to `ε'`, and `ε' ∘ refl` is `ε'`.
  have hkν' (y) (hy : y ∈ T) : rowFiniteSignedMap (𝒜 := 𝒜) k (ν'.ν y) ∈ N₀ :=
    rowFiniteSignedMap_mem_submodule_of_forall_mem_support fun x hx ↦
      hkS x ((mem_supported A _).1 (hν'T y hy) hx)
  refine RowFiniteContinuationCocycle.exists_rowFiniteParametrizedCocycle_of_homotopy_rel hmQ hN
    hε' hε'rel hT hN₀ hε'rel₀ (.refl mQ hA) _ (fun y hy ↦ by
      simpa only [RowFiniteContinuationCocycle.refl_ν] using single_mem_supported A (1 : A) hy)
    (fun y hy ↦ ?_)
    (k := -fun y ↦ k' y + rowFiniteSignedMap (𝒜 := 𝒜) k (ν'.ν y))
    (fun y ↦ neg_mem (add_mem (hk' y) (by
      convert rowFiniteSignedMap_mem_of_forall_mem_support (j := -1)
        (ν'.ν_mem_rowFiniteTotalGrading y) fun x _ ↦ by
          convert hk x using 2
          ring
      ring))) (fun y hy ↦ neg_mem (add_mem (hk'T y hy) (hkν' y hy))) fun y ↦ ?_
  · rw [RowFiniteContinuationCocycle.comp_ν]
    exact Submodule.linearCombination_mem_of_forall_mem_support _ fun x hx ↦
      hνS x ((mem_supported A _).1 (hν'T y hy) hx)
  · rw [Pi.neg_apply, map_neg, rowFiniteSignedMap_neg, LinearMap.neg_apply, ← neg_add,
      ν'.differential_add_rowFiniteSignedMap_comp hN ν hk'd hkd y,
      RowFiniteContinuationCocycle.refl_ν, linearCombination_single, one_smul, neg_sub]

/-- Two lifts between semi-free resolutions {lean}`ε` and {lean}`ε'`, in opposite directions,
compose to a continuation cocycle homotopic to the identity of the target of the second. -/
private theorem nonempty_rowFiniteParametrizedCocycle_refl_comp
    (hmQ : WellFounded fun y x ↦ y ∈ (mQ.m x).support)
    (hN : IsDGLeftModule hA 𝒩 dN) {ε : P → N} {ε' : Q → N} (hε' : ∀ y, ε' y ∈ 𝒩 (-indQ y))
    (hε'rel : ∀ c w, rowFiniteTwistedDifferential (𝒜 := 𝒜) (d := d) mQ.m c = 0 →
      linearCombination A ε' c = dN w →
        ∃ u v, rowFiniteTwistedDifferential (𝒜 := 𝒜) (d := d) mQ.m u = c ∧
          linearCombination A ε' u + dN v = w)
    (ν : RowFiniteContinuationCocycle mP mQ) (ν' : RowFiniteContinuationCocycle mQ mP)
    {k : P → N} (hk : ∀ x, k x ∈ 𝒩 (-indP x - 1))
    (hkd : ∀ x, dN (k x) + rowFiniteSignedMap (𝒜 := 𝒜) k (mP.m x) =
      ε x - linearCombination A ε' (ν.ν x))
    {k' : Q → N} (hk' : ∀ y, k' y ∈ 𝒩 (-indQ y - 1))
    (hk'd : ∀ y, dN (k' y) + rowFiniteSignedMap (𝒜 := 𝒜) k' (mQ.m y) =
      ε' y - linearCombination A ε (ν'.ν y)) :
    Nonempty (RowFiniteParametrizedCocycle (RowFiniteContinuationCocycle.refl mQ hA)
      (ν'.comp ν hA)) :=
  let ⟨H, _⟩ := exists_rowFiniteParametrizedCocycle_refl_comp_rel hmQ hN hε' hε'rel
    (S := Set.univ) (T := Set.univ) (fun _ _ _ _ ↦ Set.mem_univ _) (N₀ := ⊤)
    (fun _ _ _ ↦ Submodule.mem_top) (rel_supported_univ_top hε'rel) ν ν'
    (fun _ _ ↦ by simp [supported_univ]) (fun _ _ ↦ by simp [supported_univ]) hk
    (fun _ _ ↦ Submodule.mem_top) hkd hk' (fun _ _ ↦ Submodule.mem_top) hk'd
  ⟨H⟩

end Continuation

variable {Q : Type uQ} {indQ : Q → ℤ} {mQ : RowFiniteTwistingCocycle 𝒜 d Q indQ}

/-- *A continuation cocycle compatible with two semi-free resolutions of pairs is a homotopy
equivalence of pairs.* Let $`\varepsilon : K_{mP} \to N` and $`\varepsilon' : K_{mQ} \to N` be chain
maps from two semi-free row-finite twisted modules to the same DG left module, whose relative cycles
are relative boundaries. Let {lean}`S` and {lean}`T` be sets of generators of {lean}`mP` and
{lean}`mQ`, closed under their row relations, and $`N_0 \subseteq N` a homogeneous submodule into
which {lean}`ε'` sends {lean}`T`, such that the restrictions of {lean}`ε` and {lean}`ε'` to the
vectors carried by {lean}`S` and {lean}`T`, with values in {lean}`N₀`, are quasi-isomorphisms too.
Then every continuation cocycle {lean}`ν` from {lean}`mP` to {lean}`mQ` carrying {lean}`S` to
vectors carried by {lean}`T`, such that $`\varepsilon' \circ \nu` is homotopic to {lean}`ε` through
a homotopy {lean}`k` of degree $`-1` sending {lean}`S` into {lean}`N₀`, is part of a homology
between {lean}`mP` and {lean}`mQ` which restricts to the vectors carried by {lean}`S` and {lean}`T`:
the continuation cocycle back carries {lean}`T` to vectors carried by {lean}`S`, and the homotopies
joining both composites to the identities carry {lean}`S` and {lean}`T` to vectors carried by
{lean}`S` and {lean}`T`. -/
theorem RowFiniteContinuationCocycle.exists_rowFiniteHomologous_ν_eq_of_homotopy_rel
    (hmP : WellFounded fun y x ↦ y ∈ (mP.m x).support)
    (hmQ : WellFounded fun y x ↦ y ∈ (mQ.m x).support)
    (hN : IsDGLeftModule hA 𝒩 dN) {ε : P → N} {ε' : Q → N}
    (hε : ∀ x, ε x ∈ 𝒩 (-indP x)) (hε' : ∀ y, ε' y ∈ 𝒩 (-indQ y))
    (hε'd : ∀ y, linearCombination A ε' (mQ.m y) = dN (ε' y))
    (hεrel : ∀ c w, rowFiniteTwistedDifferential (𝒜 := 𝒜) (d := d) mP.m c = 0 →
      linearCombination A ε c = dN w →
        ∃ u v, rowFiniteTwistedDifferential (𝒜 := 𝒜) (d := d) mP.m u = c ∧
          linearCombination A ε u + dN v = w)
    (hε'rel : ∀ c w, rowFiniteTwistedDifferential (𝒜 := 𝒜) (d := d) mQ.m c = 0 →
      linearCombination A ε' c = dN w →
        ∃ u v, rowFiniteTwistedDifferential (𝒜 := 𝒜) (d := d) mQ.m u = c ∧
          linearCombination A ε' u + dN v = w)
    {S : Set P} {T : Set Q} (hS : ∀ x ∈ S, ∀ y ∈ (mP.m x).support, y ∈ S)
    (hT : ∀ y ∈ T, ∀ z ∈ (mQ.m y).support, z ∈ T) {N₀ : Submodule A N}
    (hN₀ : DirectSum.SetLike.IsHomogeneous 𝒩 N₀) (hε'T : ∀ y ∈ T, ε' y ∈ N₀)
    (hεrel₀ : ∀ c w, c ∈ supported A A S → w ∈ N₀ →
      rowFiniteTwistedDifferential (𝒜 := 𝒜) (d := d) mP.m c = 0 →
      linearCombination A ε c = dN w →
        ∃ u v, u ∈ supported A A S ∧ v ∈ N₀ ∧
          rowFiniteTwistedDifferential (𝒜 := 𝒜) (d := d) mP.m u = c ∧
          linearCombination A ε u + dN v = w)
    (hε'rel₀ : ∀ c w, c ∈ supported A A T → w ∈ N₀ →
      rowFiniteTwistedDifferential (𝒜 := 𝒜) (d := d) mQ.m c = 0 →
      linearCombination A ε' c = dN w →
        ∃ u v, u ∈ supported A A T ∧ v ∈ N₀ ∧
          rowFiniteTwistedDifferential (𝒜 := 𝒜) (d := d) mQ.m u = c ∧
          linearCombination A ε' u + dN v = w)
    (ν : RowFiniteContinuationCocycle mP mQ) (hνS : ∀ x ∈ S, ν.ν x ∈ supported A A T)
    {k : P → N} (hk : ∀ x, k x ∈ 𝒩 (-indP x - 1)) (hkS : ∀ x ∈ S, k x ∈ N₀)
    (hkd : ∀ x, dN (k x) + rowFiniteSignedMap (𝒜 := 𝒜) k (mP.m x) =
      ε x - linearCombination A ε' (ν.ν x)) :
    ∃ H : RowFiniteHomologous hA mP mQ, H.ν = ν ∧ (∀ y ∈ T, H.ν'.ν y ∈ supported A A S) ∧
      (∀ x ∈ S, H.homP.h x ∈ supported A A S) ∧ ∀ y ∈ T, H.homQ.h y ∈ supported A A T := by
  obtain ⟨ν', k', hk', hk'd, hν'k'⟩ := exists_rowFiniteContinuationCocycle_homotopy_rel hmQ hN
    hε' hε hε'd hεrel hT hN₀ hε'T hεrel₀
  obtain ⟨homQ, hhomQ⟩ := exists_rowFiniteParametrizedCocycle_refl_comp_rel hmQ hN hε' hε'rel hT
    hN₀ hε'rel₀ ν ν' hνS (fun y hy ↦ (hν'k' y hy).1) hk hkS hkd hk' (fun y hy ↦ (hν'k' y hy).2)
    hk'd
  obtain ⟨homP, hhomP⟩ := exists_rowFiniteParametrizedCocycle_refl_comp_rel hmP hN hε hεrel hS
    hN₀ hεrel₀ ν' ν (fun y hy ↦ (hν'k' y hy).1) hνS hk' (fun y hy ↦ (hν'k' y hy).2) hk'd hk hkS
    hkd
  exact ⟨⟨ν, ν', homP, homQ⟩, rfl, fun y hy ↦ (hν'k' y hy).1, hhomP, hhomQ⟩

/-- *A continuation cocycle compatible with two semi-free resolutions is a homotopy equivalence.*
Let $`\varepsilon : K_{mP} \to N` and $`\varepsilon' : K_{mQ} \to N` be chain maps from two
semi-free row-finite twisted modules, with well-founded row relations, to the same DG left module,
whose relative cycles are relative boundaries. Then every continuation cocycle {lean}`ν` from
{lean}`mP` to {lean}`mQ` such that $`\varepsilon' \circ \nu` is homotopic to {lean}`ε`, through a
homotopy {lean}`k` of degree $`-1` given on the generators, is part of a homology between {lean}`mP`
and {lean}`mQ`: there is a continuation cocycle back with both composites homotopic to the identity.
-/
theorem RowFiniteContinuationCocycle.exists_rowFiniteHomologous_ν_eq_of_homotopy
    (hmP : WellFounded fun y x ↦ y ∈ (mP.m x).support)
    (hmQ : WellFounded fun y x ↦ y ∈ (mQ.m x).support)
    (hN : IsDGLeftModule hA 𝒩 dN) {ε : P → N} {ε' : Q → N}
    (hε : ∀ x, ε x ∈ 𝒩 (-indP x)) (hε' : ∀ y, ε' y ∈ 𝒩 (-indQ y))
    (hε'd : ∀ y, linearCombination A ε' (mQ.m y) = dN (ε' y))
    (hεrel : ∀ c w, rowFiniteTwistedDifferential (𝒜 := 𝒜) (d := d) mP.m c = 0 →
      linearCombination A ε c = dN w →
        ∃ u v, rowFiniteTwistedDifferential (𝒜 := 𝒜) (d := d) mP.m u = c ∧
          linearCombination A ε u + dN v = w)
    (hε'rel : ∀ c w, rowFiniteTwistedDifferential (𝒜 := 𝒜) (d := d) mQ.m c = 0 →
      linearCombination A ε' c = dN w →
        ∃ u v, rowFiniteTwistedDifferential (𝒜 := 𝒜) (d := d) mQ.m u = c ∧
          linearCombination A ε' u + dN v = w)
    (ν : RowFiniteContinuationCocycle mP mQ) {k : P → N} (hk : ∀ x, k x ∈ 𝒩 (-indP x - 1))
    (hkd : ∀ x, dN (k x) + rowFiniteSignedMap (𝒜 := 𝒜) k (mP.m x) =
      ε x - linearCombination A ε' (ν.ν x)) :
    ∃ H : RowFiniteHomologous hA mP mQ, H.ν = ν :=
  let ⟨H, hH, _⟩ := ν.exists_rowFiniteHomologous_ν_eq_of_homotopy_rel hmP hmQ hN hε hε' hε'd hεrel
    hε'rel (S := Set.univ) (T := Set.univ) (fun _ _ _ _ ↦ Set.mem_univ _)
    (fun _ _ _ _ ↦ Set.mem_univ _) (N₀ := ⊤) (fun _ _ _ ↦ Submodule.mem_top)
    (fun _ _ ↦ Submodule.mem_top) (rel_supported_univ_top hεrel) (rel_supported_univ_top hε'rel)
    (fun _ _ ↦ by simp [supported_univ]) hk (fun _ _ ↦ Submodule.mem_top) hkd
  ⟨H, hH⟩

/-- *Semi-free resolutions of pairs are unique up to homotopy equivalence of pairs.* Let
$`\varepsilon : K_{mP} \to N` and $`\varepsilon' : K_{mQ} \to N` be chain maps from two semi-free
row-finite twisted modules, with well-founded row relations, to the same DG left module, whose
relative cycles are relative boundaries. Let {lean}`S` and {lean}`T` be sets of generators of
{lean}`mP` and {lean}`mQ`, closed under their row relations, and $`N_0 \subseteq N` a homogeneous
submodule into which {lean}`ε` and {lean}`ε'` send {lean}`S` and {lean}`T`, such that the
restrictions of {lean}`ε` and {lean}`ε'` to the vectors carried by {lean}`S` and {lean}`T`, with
values in {lean}`N₀`, are quasi-isomorphisms too: the generators in {lean}`S` and in {lean}`T` span
semi-free resolutions of {lean}`N₀`. Then {lean}`mP` and {lean}`mQ` are homologous compatibly with
these sub-resolutions: the continuation cocycles in both directions, the homotopies joining their
composites to the identities, and the homotopy $`k` joining $`\varepsilon' \circ \nu` to {lean}`ε`
all restrict to the vectors carried by {lean}`S` and {lean}`T` and to {lean}`N₀`. So the homology
restricts, generator by generator, to the two sub-resolutions of {lean}`N₀`: this compares two
compatible choices of resolutions under the inclusion $`N_0 \subseteq N`. -/
theorem exists_rowFiniteHomologous_homotopy_rel
    (hmP : WellFounded fun y x ↦ y ∈ (mP.m x).support)
    (hmQ : WellFounded fun y x ↦ y ∈ (mQ.m x).support)
    (hN : IsDGLeftModule hA 𝒩 dN) {ε : P → N} {ε' : Q → N}
    (hε : ∀ x, ε x ∈ 𝒩 (-indP x)) (hε' : ∀ y, ε' y ∈ 𝒩 (-indQ y))
    (hεd : ∀ x, linearCombination A ε (mP.m x) = dN (ε x))
    (hε'd : ∀ y, linearCombination A ε' (mQ.m y) = dN (ε' y))
    (hεrel : ∀ c w, rowFiniteTwistedDifferential (𝒜 := 𝒜) (d := d) mP.m c = 0 →
      linearCombination A ε c = dN w →
        ∃ u v, rowFiniteTwistedDifferential (𝒜 := 𝒜) (d := d) mP.m u = c ∧
          linearCombination A ε u + dN v = w)
    (hε'rel : ∀ c w, rowFiniteTwistedDifferential (𝒜 := 𝒜) (d := d) mQ.m c = 0 →
      linearCombination A ε' c = dN w →
        ∃ u v, rowFiniteTwistedDifferential (𝒜 := 𝒜) (d := d) mQ.m u = c ∧
          linearCombination A ε' u + dN v = w)
    {S : Set P} {T : Set Q} (hS : ∀ x ∈ S, ∀ y ∈ (mP.m x).support, y ∈ S)
    (hT : ∀ y ∈ T, ∀ z ∈ (mQ.m y).support, z ∈ T) {N₀ : Submodule A N}
    (hN₀ : DirectSum.SetLike.IsHomogeneous 𝒩 N₀) (hεS : ∀ x ∈ S, ε x ∈ N₀)
    (hε'T : ∀ y ∈ T, ε' y ∈ N₀)
    (hεrel₀ : ∀ c w, c ∈ supported A A S → w ∈ N₀ →
      rowFiniteTwistedDifferential (𝒜 := 𝒜) (d := d) mP.m c = 0 →
      linearCombination A ε c = dN w →
        ∃ u v, u ∈ supported A A S ∧ v ∈ N₀ ∧
          rowFiniteTwistedDifferential (𝒜 := 𝒜) (d := d) mP.m u = c ∧
          linearCombination A ε u + dN v = w)
    (hε'rel₀ : ∀ c w, c ∈ supported A A T → w ∈ N₀ →
      rowFiniteTwistedDifferential (𝒜 := 𝒜) (d := d) mQ.m c = 0 →
      linearCombination A ε' c = dN w →
        ∃ u v, u ∈ supported A A T ∧ v ∈ N₀ ∧
          rowFiniteTwistedDifferential (𝒜 := 𝒜) (d := d) mQ.m u = c ∧
          linearCombination A ε' u + dN v = w) :
    ∃ (H : RowFiniteHomologous hA mP mQ) (k : P → N), (∀ x, k x ∈ 𝒩 (-indP x - 1)) ∧
      (∀ x, dN (k x) + rowFiniteSignedMap (𝒜 := 𝒜) k (mP.m x) =
        ε x - linearCombination A ε' (H.ν.ν x)) ∧
      (∀ x ∈ S, H.ν.ν x ∈ supported A A T ∧ k x ∈ N₀) ∧
      (∀ y ∈ T, H.ν'.ν y ∈ supported A A S) ∧ (∀ x ∈ S, H.homP.h x ∈ supported A A S) ∧
      ∀ y ∈ T, H.homQ.h y ∈ supported A A T := by
  obtain ⟨ν, k, hk, hkd, hνk⟩ := exists_rowFiniteContinuationCocycle_homotopy_rel hmP hN hε hε'
    hεd hε'rel hS hN₀ hεS hε'rel₀
  obtain ⟨H, rfl, hH⟩ := ν.exists_rowFiniteHomologous_ν_eq_of_homotopy_rel hmP hmQ hN hε hε' hε'd
    hεrel hε'rel hS hT hN₀ hε'T hεrel₀ hε'rel₀ (fun x hx ↦ (hνk x hx).1) hk
    (fun x hx ↦ (hνk x hx).2) hkd
  exact ⟨H, k, hk, hkd, hνk, hH⟩

/-- *Semi-free resolutions are unique up to homotopy.* Let $`\varepsilon : K_{mP} \to N` and
$`\varepsilon' : K_{mQ} \to N` be chain maps from two semi-free row-finite twisted modules, with
well-founded row relations, to the same DG left module, whose relative cycles are relative
boundaries. Then {lean}`mP` and {lean}`mQ` are homologous. When {lean}`P` and {lean}`Q` lie in one
universe (otherwise first relabel both along {lean}`Equiv.ulift.symm` into {lean}`Type (max uP uQ)`
with {name}`TauCeti.RowFiniteHomologous.reindex`), their twisted complexes with coefficients in any
DG right module are therefore homotopy equivalent
({name}`TauCeti.RowFiniteHomologous.homotopyEquiv`). The homology is compatible with the
resolutions: a homotopy $`k`, of degree $`-1` and given on the generators, joins
$`\varepsilon' \circ \nu` to {lean}`ε`, where $`\nu` is the continuation cocycle from {lean}`mP` to
{lean}`mQ`. -/
theorem exists_rowFiniteHomologous_homotopy
    (hmP : WellFounded fun y x ↦ y ∈ (mP.m x).support)
    (hmQ : WellFounded fun y x ↦ y ∈ (mQ.m x).support)
    (hN : IsDGLeftModule hA 𝒩 dN) {ε : P → N} {ε' : Q → N}
    (hε : ∀ x, ε x ∈ 𝒩 (-indP x)) (hε' : ∀ y, ε' y ∈ 𝒩 (-indQ y))
    (hεd : ∀ x, linearCombination A ε (mP.m x) = dN (ε x))
    (hε'd : ∀ y, linearCombination A ε' (mQ.m y) = dN (ε' y))
    (hεrel : ∀ c w, rowFiniteTwistedDifferential (𝒜 := 𝒜) (d := d) mP.m c = 0 →
      linearCombination A ε c = dN w →
        ∃ u v, rowFiniteTwistedDifferential (𝒜 := 𝒜) (d := d) mP.m u = c ∧
          linearCombination A ε u + dN v = w)
    (hε'rel : ∀ c w, rowFiniteTwistedDifferential (𝒜 := 𝒜) (d := d) mQ.m c = 0 →
      linearCombination A ε' c = dN w →
        ∃ u v, rowFiniteTwistedDifferential (𝒜 := 𝒜) (d := d) mQ.m u = c ∧
          linearCombination A ε' u + dN v = w) :
    ∃ (H : RowFiniteHomologous hA mP mQ) (k : P → N), (∀ x, k x ∈ 𝒩 (-indP x - 1)) ∧
      ∀ x, dN (k x) + rowFiniteSignedMap (𝒜 := 𝒜) k (mP.m x) =
        ε x - linearCombination A ε' (H.ν.ν x) := by
  obtain ⟨ν, k, hk, hkd⟩ :=
    exists_rowFiniteContinuationCocycle_homotopy hmP hN hε hε' hεd hε'rel
  obtain ⟨H, rfl⟩ := ν.exists_rowFiniteHomologous_ν_eq_of_homotopy hmP hmQ hN hε hε' hε'd hεrel
    hε'rel hk hkd
  exact ⟨H, k, hk, hkd⟩

/-- *A quasi-isomorphism of semi-free twisted modules is a homotopy equivalence.* Let {lean}`mP` and
{lean}`mQ` be semi-free, with well-founded row relations, and let {lean}`ν` be a continuation
cocycle from {lean}`mP` to {lean}`mQ` whose relative cycles are relative boundaries. Then {lean}`ν`
is part of a homotopy equivalence: there is a continuation cocycle back with both composites
homotopic to the identity. -/
theorem RowFiniteContinuationCocycle.exists_rowFiniteHomologous_ν_eq
    (hmP : WellFounded fun y x ↦ y ∈ (mP.m x).support)
    (hmQ : WellFounded fun y x ↦ y ∈ (mQ.m x).support)
    (ν : RowFiniteContinuationCocycle mP mQ)
    (hν : ∀ c w, rowFiniteTwistedDifferential (𝒜 := 𝒜) (d := d) mP.m c = 0 →
      linearCombination A ν.ν c = rowFiniteTwistedDifferential (𝒜 := 𝒜) (d := d) mQ.m w →
      ∃ u v, rowFiniteTwistedDifferential (𝒜 := 𝒜) (d := d) mP.m u = c ∧
        linearCombination A ν.ν u + rowFiniteTwistedDifferential (𝒜 := 𝒜) (d := d) mQ.m v = w) :
    ∃ H : RowFiniteHomologous hA mP mQ, H.ν = ν := by
  have hNQ := mQ.isDGLeftModule_rowFiniteTwistedDifferential hA
  -- Lift the identity of `K_{mQ}` along `ν`.
  obtain ⟨c', k', hk', hk'd⟩ := exists_rowFiniteContinuationCocycle_homotopy hmQ hNQ
    (RowFiniteContinuationCocycle.refl mQ hA).ν_mem_rowFiniteTotalGrading
    ν.ν_mem_rowFiniteTotalGrading
    (fun y ↦ ((RowFiniteContinuationCocycle.refl mQ hA).continuation y).symm) hν
  have homQ :
      RowFiniteParametrizedCocycle (RowFiniteContinuationCocycle.refl mQ hA) (c'.comp ν hA) :=
    .ofTotalGrading (-k') (fun y ↦ neg_mem (hk' y)) fun y ↦ by
      rw [Pi.neg_apply, map_neg, rowFiniteSignedMap_neg, LinearMap.neg_apply, ← neg_add, hk'd y,
        neg_sub, RowFiniteContinuationCocycle.comp_ν]
  have hrefl : ∀ x, linearCombination A (RowFiniteContinuationCocycle.refl mQ hA).ν
      (ν.ν x) = ν.ν x := fun x ↦ by
    have := congrArg (fun μ : RowFiniteContinuationCocycle mP mQ ↦ μ.ν x) (ν.comp_refl hA)
    simpa only [RowFiniteContinuationCocycle.comp_ν] using this
  obtain ⟨homP⟩ := nonempty_rowFiniteParametrizedCocycle_refl_comp hmP hNQ
    (ε := (RowFiniteContinuationCocycle.refl mQ hA).ν) (ε' := ν.ν) ν.ν_mem_rowFiniteTotalGrading
    hν c' ν
    (k := k') hk' hk'd (k' := 0) (fun _ ↦ zero_mem _)
    (fun x ↦ by simp [hrefl, rowFiniteSignedMap_apply])
  exact ⟨⟨ν, c', homP, homQ⟩, rfl⟩

end Homologous

end TauCeti
