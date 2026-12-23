/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Algebra.ApproximateDiagonal
public import TauCeti.Analysis.Normed.Algebra.Arens.Basic
public import TauCeti.Analysis.Normed.Module.Dual.Bimodule
import TauCeti.Analysis.Normed.Module.Dual.ClusterPt
import TauCeti.Analysis.Normed.Module.Dual.Goldstine
import scripts.DocRoles

set_option doc.verso true

/-!
# Virtual diagonals of Banach algebras

Let $`A` be a possibly nonunital Banach algebra over $`\mathbb{k}`. Its completed projective tensor
square $`A \mathbin{\hat{\otimes}_\pi} A` carries the outer bimodule actions
$`\operatorname{mulLeft}(\mathbb{k}, A)` and $`\operatorname{mulRight}(\mathbb{k}, A)`, and
multiplication induces the bounded bimodule contraction
$`\Delta = \operatorname{mul}'(\mathbb{k}, A)`, a continuous $`\mathbb{k}`-linear map from
$`A \mathbin{\hat{\otimes}_\pi} A` to $`A`. Giving each bidual the iterated dual actions
$`\operatorname{dualAction}(\operatorname{dualAction}(\cdot))`, an element
$`M \in (A \mathbin{\hat{\otimes}_\pi} A)^{**}` is a _virtual diagonal_ of $`A`
({forward}`TauCeti.IsVirtualDiagonal`) if

$`a \cdot M = M \cdot a` and $`a \cdot \Delta\cdot\cdot M = J_A(a)`

for every $`a : A`, where $`J_A = \operatorname{inclusionInDoubleDual}(\mathbb{k}, A)` (see
{name}`NormedSpace.inclusionInDoubleDual`). Virtual diagonals linearize approximate diagonals into a
single element of $`(A \mathbin{\hat{\otimes}_\pi} A)^{**}`: they give B. E. Johnson's bidual
characterization of amenable Banach algebras and allow derivation innerness and kernel corrections
to be carried out algebraically without repeated weak-star limits.

Because $`\Delta` intertwines the outer actions with left and right multiplication on $`A`, the
commutation law $`a \cdot M = M \cdot a` automatically gives the symmetric identity
$`\Delta\cdot\cdot M \cdot a = J_A(a)`, and $`\Delta\cdot\cdot M` is a mixed identity of
$`A\cdot\cdot` for the two Arens products
($`\operatorname{arensMul}(\mathbb{k}, A, F, \Delta\cdot\cdot M) = F` and
$`\operatorname{arensMulRev}(\mathbb{k}, A, \Delta\cdot\cdot M, F) = F`).

Any weak-star cluster point in $`(A \mathbin{\hat{\otimes}_\pi} A)^{**}` of an approximate diagonal
is a virtual diagonal, so over a proper scalar field an approximate diagonal bounded by $`C` yields
a virtual diagonal of norm at most $`C` by Banach–Alaoglu. Conversely, over $`\mathbb{R}` or
$`\mathbb{C}`, bidual norm approximation ({name}`StrongDual.exists_norm_le_and_forall_norm_sub_lt`)
approximates a virtual diagonal $`M` on every finite subset of $`A` by tensors of norm at most
$`\|M\|`, producing an approximate diagonal bounded by $`\|M\|`. Thus a Banach algebra over
$`\mathbb{R}` or $`\mathbb{C}` has a virtual diagonal of norm at most $`C` if and only if it has an
approximate diagonal bounded by $`C`.

Moreover, pushing the operator $`\Phi`, a continuous $`\mathbb{k}`-linear map from
$`A \mathbin{\hat{\otimes}_\pi} A` to $`E^*`, induced by $`(a, b) \mapsto a \cdot D b` through a
virtual diagonal $`M` shows directly that every bounded derivation $`D` into the dual $`E^*` of a
seminormed $`A`-bimodule $`E` is inner
({forward (full := TauCeti.IsVirtualDiagonal.exists_eq_dualAction_sub_dualAction)}`IsVirtualDiagonal.exists_eq_dualAction_sub_dualAction`,
and hence
{forward (full := TauCeti.IsApproximateDiagonal.exists_eq_dualAction_sub_dualAction)}`IsApproximateDiagonal.exists_eq_dualAction_sub_dualAction`).

## Main definitions

* {forward}`TauCeti.IsVirtualDiagonal`: virtual diagonals in
  $`(A \mathbin{\hat{\otimes}_\pi} A)^{**}`.

## Main results

* {forward}`TauCeti.isVirtualDiagonal_iff`: pointwise characterization of
  {forward (full := TauCeti.IsVirtualDiagonal)}`IsVirtualDiagonal` on
  $`(A \mathbin{\hat{\otimes}_\pi} A)^*` and $`A^*`.
* {forward}`TauCeti.IsVirtualDiagonal.dualAction_mul_flip_precomp_precomp_mul'`,
  {forward}`TauCeti.IsVirtualDiagonal.arensMul_precomp_precomp_mul'`,
  {forward}`TauCeti.IsVirtualDiagonal.arensMulRev_precomp_precomp_mul'`: right-action symmetry and
  mixed-identity laws for $`\Delta\cdot\cdot M`.
* {forward}`TauCeti.IsApproximateDiagonal.isVirtualDiagonal_of_mapClusterPt`,
  {forward}`TauCeti.IsApproximateDiagonal.isVirtualDiagonal_inclusionInDoubleDual`, and
  {forward}`TauCeti.IsApproximateDiagonal.exists_isVirtualDiagonal`: passage from approximate
  diagonals to virtual diagonals.
* {forward}`TauCeti.IsVirtualDiagonal.exists_isApproximateDiagonal`: passage from a virtual diagonal
  $`M` to an approximate diagonal bounded by $`\|M\|`.
* {forward}`TauCeti.exists_isVirtualDiagonal_norm_le_iff_exists_isApproximateDiagonal` and
  {forward}`TauCeti.exists_isVirtualDiagonal_iff_exists_isApproximateDiagonal`: equivalence of
  virtual diagonals and bounded approximate diagonals.
* {forward}`TauCeti.IsVirtualDiagonal.exists_eq_dualAction_sub_dualAction` and
  {forward}`TauCeti.IsApproximateDiagonal.exists_eq_dualAction_sub_dualAction`: virtual diagonals
  (over a complete field) and bounded approximate diagonals (over a proper field) force all bounded
  derivations into dual bimodules to be inner.

## References

* B. E. Johnson, _Approximate diagonals and cohomology of certain annihilator Banach algebras_,
  Amer. J. Math. 94 (1972), 685–698.
* V. Runde, _Lectures on Amenability_, Springer, 2002, §2.2, Theorem 2.2.4.
* H. G. Dales, _Banach Algebras and Automatic Continuity_, §2.9.
-/

public section

noncomputable section

open Filter NormedSpace Topology ContinuousLinearMap
open scoped TensorProduct

namespace TauCeti

open CompletedProjectiveTensor

-- Shorten instance search for iterated duals of `A` and `A ⊗̂π A`.
attribute [local instance] ContinuousLinearMap.strongDualSeminormedAddCommGroup
  ContinuousLinearMap.strongDualNormedSpace
  ContinuousLinearMap.strongBidualSeminormedAddCommGroup
  ContinuousLinearMap.strongBidualNormedSpace

section VirtualDiagonal

variable (𝕜 : Type*) {A : Type*} [NontriviallyNormedField 𝕜] [NonUnitalNormedRing A]
  [NormedSpace 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [CompleteSpace A]

/-- An element {lean}`M` of $`(A \mathbin{\hat{\otimes}_\pi} A)^{**}` is a _virtual diagonal_ of the
Banach algebra {lean}`A` if $`a \cdot M = M \cdot a` and $`a \cdot \Delta\cdot\cdot M = J_A(a)` for
every $`a : A`, where $`A \mathbin{\hat{\otimes}_\pi} A` has the outer actions {lean}`mulLeft 𝕜 A`
and {lean}`mulRight 𝕜 A`, {lean}`A` has left multiplication {lean}`ContinuousLinearMap.mul 𝕜 A`,
each bidual carries the iterated dual actions
$`\operatorname{dualAction}(\operatorname{dualAction}(\cdot))`, $`\Delta` = {lean}`mul' 𝕜 A` is the
multiplication map, and $`J_A = \operatorname{inclusionInDoubleDual}(\mathbb{k}, A)` is the
canonical map into $`A\cdot\cdot`. -/
structure IsVirtualDiagonal
    (M : StrongDual 𝕜 (StrongDual 𝕜 (CompletedProjectiveTensor 𝕜 A A))) : Prop where
  /-- The biduals of the outer left and right actions of {lean}`A` agree on {lean}`M`:
  $`a \cdot M = M \cdot a`. -/
  dualAction_mulLeft_eq_mulRight (a : A) :
    dualAction (dualAction (mulLeft 𝕜 A)) a M = dualAction (dualAction (mulRight 𝕜 A)) a M
  /-- Left action of {lean}`a` on $`\Delta\cdot\cdot M` recovers the canonical image $`J_A a`. -/
  dualAction_mul_precomp_precomp_mul' (a : A) :
    dualAction (dualAction (ContinuousLinearMap.mul 𝕜 A)) a
      (precomp 𝕜 (precomp 𝕜 (mul' 𝕜 A)) M) = inclusionInDoubleDual 𝕜 A a

variable {𝕜}

namespace IsVirtualDiagonal

variable {M : StrongDual 𝕜 (StrongDual 𝕜 (CompletedProjectiveTensor 𝕜 A A))}

/-- Pointwise form of $`a \cdot M = M \cdot a`:
$`M(\varphi \circ \operatorname{mulLeft}(a)) = M(\varphi \circ \operatorname{mulRight}(a))` for
every $`\varphi \in (A \mathbin{\hat{\otimes}_\pi} A)^*`. -/
theorem apply_comp_mulLeft_eq_mulRight (hM : IsVirtualDiagonal 𝕜 M) (a : A)
    (φ : StrongDual 𝕜 (CompletedProjectiveTensor 𝕜 A A)) :
    M (φ.comp (mulLeft 𝕜 A a)) = M (φ.comp (mulRight 𝕜 A a)) := by
  have h := congr($(hM.dualAction_mulLeft_eq_mulRight a) φ)
  simpa only [dualAction_apply_apply, dualAction_apply, precomp_apply, comp_apply] using h

/-- Pointwise form of $`a \cdot \Delta\cdot\cdot M = J_A(a)`:
$`M(f \circ \operatorname{mul}(a) \circ \Delta) = f(a)` for every $`f \in A^*`. -/
theorem apply_comp_mul_comp_mul' (hM : IsVirtualDiagonal 𝕜 M) (a : A) (f : StrongDual 𝕜 A) :
    M ((f.comp (ContinuousLinearMap.mul 𝕜 A a)).comp (mul' 𝕜 A)) = f a := by
  have h := congr($(hM.dualAction_mul_precomp_precomp_mul' a) f)
  simpa only [dualAction_apply_apply, dualAction_apply, precomp_apply, comp_apply, dual_def]
    using h

end IsVirtualDiagonal

/-- Pointwise characterization of a virtual diagonal by its functional equations on
$`(A \mathbin{\hat{\otimes}_\pi} A)^*` and $`A^*`. -/
theorem isVirtualDiagonal_iff
    {M : StrongDual 𝕜 (StrongDual 𝕜 (CompletedProjectiveTensor 𝕜 A A))} :
    IsVirtualDiagonal 𝕜 M ↔
      (∀ (a : A) (φ : StrongDual 𝕜 (CompletedProjectiveTensor 𝕜 A A)),
        M (φ.comp (mulLeft 𝕜 A a)) = M (φ.comp (mulRight 𝕜 A a))) ∧
      ∀ (a : A) (f : StrongDual 𝕜 A),
        M ((f.comp (ContinuousLinearMap.mul 𝕜 A a)).comp (mul' 𝕜 A)) = f a :=
  ⟨fun hM ↦ ⟨hM.apply_comp_mulLeft_eq_mulRight, hM.apply_comp_mul_comp_mul'⟩,
    fun ⟨hcomm, hmul⟩ ↦
      { dualAction_mulLeft_eq_mulRight a := ext fun φ ↦ by
          simpa only [dualAction_apply_apply, dualAction_apply, precomp_apply, comp_apply] using
            hcomm a φ
        dualAction_mul_precomp_precomp_mul' a := ext fun f ↦ by
          simpa only [dualAction_apply_apply, dualAction_apply, precomp_apply, comp_apply,
            dual_def] using hmul a f }⟩

namespace IsVirtualDiagonal

section Algebraic

variable {M : StrongDual 𝕜 (StrongDual 𝕜 (CompletedProjectiveTensor 𝕜 A A))}

/-- Construct a virtual diagonal from its pointwise functional equations on
$`(A \mathbin{\hat{\otimes}_\pi} A)^*` and $`A^*`. -/
theorem of_forall_apply
    (hcomm : ∀ (a : A) (φ : StrongDual 𝕜 (CompletedProjectiveTensor 𝕜 A A)),
      M (φ.comp (mulLeft 𝕜 A a)) = M (φ.comp (mulRight 𝕜 A a)))
    (hmul : ∀ (a : A) (f : StrongDual 𝕜 A),
      M ((f.comp (ContinuousLinearMap.mul 𝕜 A a)).comp (mul' 𝕜 A)) = f a) :
    IsVirtualDiagonal 𝕜 M :=
  isVirtualDiagonal_iff.2 ⟨hcomm, hmul⟩

/-- Pointwise right-multiplication identity for a virtual diagonal:
$`M(f \circ (\cdot \cdot a) \circ \Delta) = f(a)` for every $`f \in A^*`. -/
theorem apply_comp_mul_flip_comp_mul' (hM : IsVirtualDiagonal 𝕜 M) (a : A) (f : StrongDual 𝕜 A) :
    M ((f.comp ((ContinuousLinearMap.mul 𝕜 A).flip a)).comp (mul' 𝕜 A)) = f a := by
  rw [comp_assoc, ← mul'_comp_mulRight, ← comp_assoc, ← hM.apply_comp_mulLeft_eq_mulRight a,
    comp_assoc, mul'_comp_mulLeft, ← comp_assoc, hM.apply_comp_mul_comp_mul']

/-- Right action of {lean}`a` on $`\Delta\cdot\cdot M` also recovers $`J_A a`:
$`\Delta\cdot\cdot M \cdot a = J_A(a)`. -/
theorem dualAction_mul_flip_precomp_precomp_mul' (hM : IsVirtualDiagonal 𝕜 M) (a : A) :
    dualAction (dualAction (ContinuousLinearMap.mul 𝕜 A).flip) a
      (precomp 𝕜 (precomp 𝕜 (mul' 𝕜 A)) M) = inclusionInDoubleDual 𝕜 A a :=
  ext fun f ↦ by
    simpa only [dualAction_apply_apply, dualAction_apply, precomp_apply, comp_apply, dual_def] using
      hM.apply_comp_mul_flip_comp_mul' a f

/-- The image $`\Delta\cdot\cdot M` of a virtual diagonal in $`A\cdot\cdot` is a right identity for
the first Arens product. -/
theorem arensMul_precomp_precomp_mul' (hM : IsVirtualDiagonal 𝕜 M)
    (F : StrongDual 𝕜 (StrongDual 𝕜 A)) :
    arensMul 𝕜 A F (precomp 𝕜 (precomp 𝕜 (mul' 𝕜 A)) M) = F := by
  ext f
  rw [arensMul_apply]
  congr 1
  ext a
  rw [bilinearTranspose_apply, precomp_apply, comp_apply, ← hM.apply_comp_mul_comp_mul' a f]
  congr 1
  ext m
  simp

/-- The image $`\Delta\cdot\cdot M` of a virtual diagonal in $`A\cdot\cdot` is a left identity for
the second Arens product. -/
theorem arensMulRev_precomp_precomp_mul' (hM : IsVirtualDiagonal 𝕜 M)
    (F : StrongDual 𝕜 (StrongDual 𝕜 A)) :
    arensMulRev 𝕜 A (precomp 𝕜 (precomp 𝕜 (mul' 𝕜 A)) M) F = F := by
  ext f
  rw [arensMulRev_apply]
  congr 1
  ext a
  rw [bilinearTranspose_apply, precomp_apply, comp_apply, ← hM.apply_comp_mul_flip_comp_mul' a f]
  congr 1
  ext m
  simp

end Algebraic

end IsVirtualDiagonal

/-- Any weak-star cluster point in $`(A \mathbin{\hat{\otimes}_\pi} A)^{**}` of an approximate
diagonal is a virtual diagonal. The approximate diagonal need not be norm bounded once the cluster
point is given. -/
theorem IsApproximateDiagonal.isVirtualDiagonal_of_mapClusterPt
    {l : Filter (CompletedProjectiveTensor 𝕜 A A)} (hl : IsApproximateDiagonal 𝕜 l)
    {M : StrongDual 𝕜 (StrongDual 𝕜 (CompletedProjectiveTensor 𝕜 A A))}
    (hM : MapClusterPt (StrongDual.toWeakDual M) l
      (fun m ↦ StrongDual.toWeakDual (inclusionInDoubleDual 𝕜 _ m))) :
    IsVirtualDiagonal 𝕜 M := by
  refine .of_forall_apply (fun a φ ↦ ?_) (fun a f ↦ ?_)
  · have h0 : M (φ.comp (mulLeft 𝕜 A a - mulRight 𝕜 A a)) = 0 := by
      refine hM.apply_eq_of_tendsto_inclusionInDoubleDual _ ?_
      simpa only [Function.comp_def, comp_apply, sub_apply, map_zero] using
        (φ.continuous.tendsto 0).comp (hl.tendsto_mulLeft_sub_mulRight a)
    rwa [comp_sub, map_sub, sub_eq_zero] at h0
  · refine hM.apply_eq_of_tendsto_inclusionInDoubleDual _ ?_
    simpa only [Function.comp_def, comp_apply, mul_apply'] using
      (f.continuous.tendsto a).comp (hl.tendsto_mul_mul' a)

/-- If the constant filter {lean}`(pure m : Filter (CompletedProjectiveTensor 𝕜 A A))` on
$`A \mathbin{\hat{\otimes}_\pi} A` is an approximate diagonal, then the canonical bidual image of
{lean}`m` is a virtual diagonal. -/
theorem IsApproximateDiagonal.isVirtualDiagonal_inclusionInDoubleDual
    {m : CompletedProjectiveTensor 𝕜 A A} (hm : IsApproximateDiagonal 𝕜 (pure m)) :
    IsVirtualDiagonal 𝕜 (inclusionInDoubleDual 𝕜 _ m) :=
  hm.isVirtualDiagonal_of_mapClusterPt
    (tendsto_pure_nhds (fun x ↦ StrongDual.toWeakDual (inclusionInDoubleDual 𝕜 _ x)) m).mapClusterPt

/-- Over a proper scalar field, a Banach algebra with an approximate diagonal bounded by {lean}`C`
has a virtual diagonal of norm at most {lean}`C`. -/
theorem IsApproximateDiagonal.exists_isVirtualDiagonal [ProperSpace 𝕜]
    {l : Filter (CompletedProjectiveTensor 𝕜 A A)} (hl : IsApproximateDiagonal 𝕜 l) {C : ℝ}
    (hC : ∀ᶠ m in l, ‖m‖ ≤ C) :
    ∃ M : StrongDual 𝕜 (StrongDual 𝕜 (CompletedProjectiveTensor 𝕜 A A)),
      IsVirtualDiagonal 𝕜 M ∧ ‖M‖ ≤ C := by
  have := hl.neBot
  obtain ⟨M, hMC, hM⟩ := hC.exists_mapClusterPt_inclusionInDoubleDual (𝕜 := 𝕜)
  exact ⟨M, hl.isVirtualDiagonal_of_mapClusterPt hM, hMC⟩

end VirtualDiagonal

section Goldstine

variable {𝕜 A : Type*} [RCLike 𝕜] [NonUnitalNormedRing A] [NormedSpace 𝕜 A]
  [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [CompleteSpace A]

/-- Over $`\mathbb{R}` or $`\mathbb{C}`, every virtual diagonal {lean}`M` of a Banach algebra
{lean}`A` yields an approximate diagonal bounded by $`\|M\|`. -/
theorem IsVirtualDiagonal.exists_isApproximateDiagonal
    {M : StrongDual 𝕜 (StrongDual 𝕜 (CompletedProjectiveTensor 𝕜 A A))}
    (hM : IsVirtualDiagonal 𝕜 M) :
    ∃ l : Filter (CompletedProjectiveTensor 𝕜 A A),
      IsApproximateDiagonal 𝕜 l ∧ ∀ᶠ m in l, ‖m‖ ≤ ‖M‖ := by
  rw [exists_isApproximateDiagonal_iff_forall_finset]
  intro s ε hε
  let Z : s ⊕ s → Type _
    | .inl _ => CompletedProjectiveTensor 𝕜 A A
    | .inr _ => A
  let : ∀ i, SeminormedAddCommGroup (Z i)
    | .inl _ => inferInstance
    | .inr _ => inferInstance
  let : ∀ i, NormedSpace 𝕜 (Z i)
    | .inl _ => inferInstance
    | .inr _ => inferInstance
  let S : ∀ i, CompletedProjectiveTensor 𝕜 A A →L[𝕜] Z i
    | .inl a => mulLeft 𝕜 A a.val - mulRight 𝕜 A a.val
    | .inr a => ContinuousLinearMap.mul 𝕜 A a.val ∘L mul' 𝕜 A
  let z : ∀ i, Z i
    | .inl _ => 0
    | .inr a => a.val
  have hS_inl (a : s) : S (.inl a) = mulLeft 𝕜 A a.val - mulRight 𝕜 A a.val := rfl
  have hS_inr (a : s) : S (.inr a) = ContinuousLinearMap.mul 𝕜 A a.val ∘L mul' 𝕜 A := rfl
  have hz_inl (a : s) : z (.inl a) = 0 := rfl
  have hz_inr (a : s) : z (.inr a) = a.val := rfl
  have hz : ∀ i (f : StrongDual 𝕜 (Z i)), M (f.comp (S i)) = f (z i) := by
    rintro (a | a) f
    · rw [hS_inl a, hz_inl a, comp_sub, map_sub, hM.apply_comp_mulLeft_eq_mulRight, sub_self,
        map_zero]
    · rw [hS_inr a, hz_inr a]
      exact hM.apply_comp_mul_comp_mul' a.val f
  obtain ⟨m, hm, happrox⟩ := M.exists_norm_le_and_forall_norm_sub_lt S z hz le_rfl hε
  refine ⟨m, hm, fun a ha ↦ ?_⟩
  have h₁ := happrox (.inl ⟨a, ha⟩)
  have h₂ := happrox (.inr ⟨a, ha⟩)
  rw [hS_inl ⟨a, ha⟩, hz_inl ⟨a, ha⟩, sub_zero, sub_apply] at h₁
  rw [hS_inr ⟨a, ha⟩, hz_inr ⟨a, ha⟩, comp_apply, mul_apply'] at h₂
  exact ⟨h₁, h₂⟩

/-- Over $`\mathbb{R}` or $`\mathbb{C}`, a Banach algebra has a virtual diagonal of norm at most
{lean}`C` if and only if it has an approximate diagonal bounded by {lean}`C`. -/
theorem exists_isVirtualDiagonal_norm_le_iff_exists_isApproximateDiagonal {C : ℝ} :
    (∃ M : StrongDual 𝕜 (StrongDual 𝕜 (CompletedProjectiveTensor 𝕜 A A)),
      IsVirtualDiagonal 𝕜 M ∧ ‖M‖ ≤ C) ↔
      ∃ l : Filter (CompletedProjectiveTensor 𝕜 A A),
        IsApproximateDiagonal 𝕜 l ∧ ∀ᶠ m in l, ‖m‖ ≤ C := by
  refine ⟨fun ⟨M, hM, hMC⟩ ↦ ?_, fun ⟨l, hl, hC⟩ ↦ hl.exists_isVirtualDiagonal hC⟩
  obtain ⟨l, hl, hm⟩ := hM.exists_isApproximateDiagonal
  exact ⟨l, hl, hm.mono fun _ h ↦ h.trans hMC⟩

/-- Over $`\mathbb{R}` or $`\mathbb{C}`, a Banach algebra has a virtual diagonal if and only if it
has a bounded approximate diagonal. -/
theorem exists_isVirtualDiagonal_iff_exists_isApproximateDiagonal :
    (∃ M : StrongDual 𝕜 (StrongDual 𝕜 (CompletedProjectiveTensor 𝕜 A A)),
      IsVirtualDiagonal 𝕜 M) ↔
      ∃ (C : ℝ) (l : Filter (CompletedProjectiveTensor 𝕜 A A)),
        IsApproximateDiagonal 𝕜 l ∧ ∀ᶠ m in l, ‖m‖ ≤ C :=
  ⟨fun ⟨M, hM⟩ ↦ ⟨‖M‖, hM.exists_isApproximateDiagonal⟩,
    fun ⟨_, _, hl, hC⟩ ↦ let ⟨M, hM, _⟩ := hl.exists_isVirtualDiagonal hC; ⟨M, hM⟩⟩

end Goldstine

section Examples

section Subsingleton

variable (𝕜 : Type*) {A : Type*} [NontriviallyNormedField 𝕜] [NonUnitalNormedRing A]
  [NormedSpace 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [CompleteSpace A] [Subsingleton A]

/-- In a zero Banach algebra, $`0` is a virtual diagonal. -/
theorem isVirtualDiagonal_zero :
    IsVirtualDiagonal 𝕜 (0 : StrongDual 𝕜 (StrongDual 𝕜 (CompletedProjectiveTensor 𝕜 A A))) := by
  simpa using (isApproximateDiagonal_pure_zero 𝕜 (A := A)).isVirtualDiagonal_inclusionInDoubleDual

end Subsingleton

section Unital

variable {𝕜 A : Type*} [NontriviallyNormedField 𝕜] [NormedRing A] [NormedAlgebra 𝕜 A]
  [CompleteSpace A]

/-- In a unital Banach algebra, the canonical bidual image of a diagonal
$`m \in A \mathbin{\hat{\otimes}_\pi} A` is a virtual diagonal. -/
theorem isVirtualDiagonal_inclusionInDoubleDual {m : CompletedProjectiveTensor 𝕜 A A}
    (hm : ∀ a, mulLeft 𝕜 A a m = mulRight 𝕜 A a m) (h1 : mul' 𝕜 A m = 1) :
    IsVirtualDiagonal 𝕜 (inclusionInDoubleDual 𝕜 _ m) :=
  (isApproximateDiagonal_pure hm h1).isVirtualDiagonal_inclusionInDoubleDual

variable (𝕜) in
/-- For a complete base field over itself, the canonical bidual image of $`1 \otimes 1` is a virtual
diagonal. -/
theorem isVirtualDiagonal_inclusionInDoubleDual_one_tmul_one [CompleteSpace 𝕜] :
    IsVirtualDiagonal 𝕜
      (inclusionInDoubleDual 𝕜 _
        ((⟨1 ⊗ₜ 1⟩ : ProjectiveTensor 𝕜 𝕜 𝕜) : CompletedProjectiveTensor 𝕜 𝕜 𝕜)) :=
  (isApproximateDiagonal_pure_one_tmul_one 𝕜).isVirtualDiagonal_inclusionInDoubleDual

end Unital

end Examples

section Derivation

variable {𝕜 A E : Type*} [NontriviallyNormedField 𝕜] [NonUnitalNormedRing A] [NormedSpace 𝕜 A]
  [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [CompleteSpace A]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  {L R : A →L[𝕜] E →L[𝕜] E}

/-- The bounded operator $`A \mathbin{\hat{\otimes}_\pi} A \to E^*` induced by the bounded bilinear
map $`(a, b) \mapsto a \cdot D b`. -/
private abbrev leftDerivationLift [CompleteSpace 𝕜] (R : A →L[𝕜] E →L[𝕜] E)
    (D : A →L[𝕜] StrongDual 𝕜 E) : CompletedProjectiveTensor 𝕜 A A →L[𝕜] StrongDual 𝕜 E :=
  let : NormedAddCommGroup (StrongDual 𝕜 E) := ContinuousLinearMap.normedAddCommGroup
  liftIsometry 𝕜 A A (StrongDual 𝕜 E) ((compL 𝕜 E E 𝕜).bilinearComp D R).flip

/-- The commutator of $`\Phi m` with {lean}`a`, where $`\Phi` is induced by
$`(a, b) \mapsto a \cdot D b`:
$`a \cdot \Phi m - \Phi m \cdot a = \Phi (a \cdot m - m \cdot a) + \Delta m \cdot D a`. -/
private theorem dualAction_leftDerivationLift_sub [CompleteSpace 𝕜]
    (hR : ∀ a b x, R (a * b) x = R b (R a x)) (hLR : ∀ a b x, L a (R b x) = R b (L a x))
    {D : A →L[𝕜] StrongDual 𝕜 E}
    (hD : ∀ a b, D (a * b) = dualAction R a (D b) + dualAction L b (D a))
    (a : A) (m : CompletedProjectiveTensor 𝕜 A A) :
    dualAction R a (leftDerivationLift R D m) - dualAction L a (leftDerivationLift R D m) =
      leftDerivationLift R D (mulLeft 𝕜 A a m - mulRight 𝕜 A a m) +
        dualAction R (mul' 𝕜 A m) (D a) := by
  let : NormedAddCommGroup (StrongDual 𝕜 E) := ContinuousLinearMap.normedAddCommGroup
  have key : (dualAction R a - dualAction L a) ∘L leftDerivationLift R D =
      leftDerivationLift R D ∘L (mulLeft 𝕜 A a - mulRight 𝕜 A a) +
        (compL 𝕜 E E 𝕜 (D a) ∘L R) ∘L mul' 𝕜 A := by
    refine continuousLinearMap_ext fun x y ↦ ?_
    ext z
    simp [ProjectiveTensor.liftIsometry_apply_tmul, hD, hR, hLR]
    ring
  ext x
  simpa using congr($key m x)

/-- If a Banach algebra {lean}`A` over a complete scalar field has a virtual diagonal {lean}`M`,
then every bounded derivation {lean}`D` of {lean}`A` into the dual $`E^*` of a seminormed
{lean}`A`-bimodule {lean}`E` is inner: $`D a = a \cdot \varphi - \varphi \cdot a` for some
$`\varphi \in E^*`, where $`E^*` has left action {lean}`dualAction R` and right action
{lean}`dualAction L`. Neither {lean}`A` nor the actions need to be unital or contractive, and
{lean}`E` need not be complete or essential. -/
theorem IsVirtualDiagonal.exists_eq_dualAction_sub_dualAction [CompleteSpace 𝕜]
    {M : StrongDual 𝕜 (StrongDual 𝕜 (CompletedProjectiveTensor 𝕜 A A))}
    (hM : IsVirtualDiagonal 𝕜 M)
    (hL : ∀ a b x, L (a * b) x = L a (L b x)) (hR : ∀ a b x, R (a * b) x = R b (R a x))
    (hLR : ∀ a b x, L a (R b x) = R b (L a x)) (D : A →L[𝕜] StrongDual 𝕜 E)
    (hD : ∀ a b, D (a * b) = dualAction R a (D b) + dualAction L b (D a)) :
    ∃ φ : StrongDual 𝕜 E, ∀ a, D a = dualAction R a φ - dualAction L a φ := by
  set Φ := leftDerivationLift R D
  set J := inclusionInDoubleDual 𝕜 E
  let φ : StrongDual 𝕜 E := M ∘L precomp 𝕜 Φ ∘L J
  let ψ : StrongDual 𝕜 E := M ∘L precomp 𝕜 (D ∘L mul' 𝕜 A) ∘L J
  let ρ : StrongDual 𝕜 E := M ∘L precomp 𝕜 ((dualAction R).flip ψ ∘L mul' 𝕜 A) ∘L J
  -- Pushing `a · Φ m - Φ m · a = Φ (a · m - m · a) + D (Δ m * a) - D (Δ m) · a` through `M`
  -- gives `D a = a · φ - φ · a + ψ · a`.
  have hDφψ (a : A) (x : E) : D a x = φ (R a x) - φ (L a x) + ψ (L a x) := by
    have hkey : (J (R a x)).comp Φ - (J (L a x)).comp Φ =
        ((J x).comp Φ).comp (mulLeft 𝕜 A a) - ((J x).comp Φ).comp (mulRight 𝕜 A a) +
          (((J x).comp D).comp ((ContinuousLinearMap.mul 𝕜 A).flip a)).comp (mul' 𝕜 A) -
            (J (L a x)).comp (D ∘L mul' 𝕜 A) := by
      refine ContinuousLinearMap.ext fun m ↦ ?_
      have hm := congr($(dualAction_leftDerivationLift_sub hR hLR hD a m) x)
      have hDm := congr($(hD (mul' 𝕜 A m) a) x)
      simp only [Φ, J, map_sub, sub_apply, add_apply, comp_apply, dual_def, flip_apply,
        mul_apply', dualAction_apply_apply] at hm hDm ⊢
      linear_combination hm - hDm
    have hMkey := congrArg M hkey
    simp only [map_sub, map_add, hM.apply_comp_mulLeft_eq_mulRight, sub_self, zero_add,
      hM.apply_comp_mul_flip_comp_mul', J, comp_apply, dual_def] at hMkey
    simp only [φ, ψ, J, comp_apply, precomp_apply]
    linear_combination -hMkey
  -- Since `D` and the inner derivation of `φ` are derivations, `ψ (b · x · a) = 0`.
  have hψLR (a b : A) (x : E) : ψ (R a (L b x)) = 0 := by
    have := congr($(hD a b) x)
    simp only [dualAction_apply_apply, add_apply, hDφψ, hL, hR, hLR] at this
    linear_combination -this
  -- Hence `a · ρ = a · ψ` and `ρ · a = 0`, so `φ + ρ - ψ` implements `D`.
  have hρR (a : A) (x : E) : ρ (R a x) = ψ (R a x) := by
    have hEq : (J (R a x)).comp ((dualAction R).flip ψ ∘L mul' 𝕜 A) =
        ((ψ.comp (R.flip x)).comp (ContinuousLinearMap.mul 𝕜 A a)).comp (mul' 𝕜 A) :=
      ContinuousLinearMap.ext fun m ↦ by simp [J, hR]
    simpa only [ρ, comp_apply, precomp_apply, flip_apply, hEq] using
      hM.apply_comp_mul_comp_mul' a (ψ.comp (R.flip x))
  have hρL (a : A) (x : E) : ρ (L a x) = 0 := by
    have hEq : (J (L a x)).comp ((dualAction R).flip ψ) = 0 := by
      ext b
      simp [J, hψLR]
    simp [ρ, ← comp_assoc, hEq]
  refine ⟨φ + ρ - ψ, fun a ↦ ?_⟩
  ext x
  simp only [dualAction_apply_apply, sub_apply, add_apply, hDφψ, hρR, hρL]
  ring

/-- If a Banach algebra {lean}`A` over a proper scalar field has a bounded approximate diagonal,
then every bounded derivation {lean}`D` of {lean}`A` into the dual $`E^*` of a seminormed
{lean}`A`-bimodule {lean}`E` is inner: $`D a = a \cdot \varphi - \varphi \cdot a` for some
$`\varphi \in E^*`, where $`E^*` has left action {lean}`dualAction R` and right action
{lean}`dualAction L`. Neither {lean}`A` nor the actions need to be unital or contractive, and
{lean}`E` need not be complete or essential. -/
theorem IsApproximateDiagonal.exists_eq_dualAction_sub_dualAction [ProperSpace 𝕜]
    {l : Filter (CompletedProjectiveTensor 𝕜 A A)} (h : IsApproximateDiagonal 𝕜 l) {C : ℝ}
    (hC : ∀ᶠ m in l, ‖m‖ ≤ C)
    (hL : ∀ a b x, L (a * b) x = L a (L b x)) (hR : ∀ a b x, R (a * b) x = R b (R a x))
    (hLR : ∀ a b x, L a (R b x) = R b (L a x)) (D : A →L[𝕜] StrongDual 𝕜 E)
    (hD : ∀ a b, D (a * b) = dualAction R a (D b) + dualAction L b (D a)) :
    ∃ φ : StrongDual 𝕜 E, ∀ a, D a = dualAction R a φ - dualAction L a φ := by
  obtain ⟨M, hM, -⟩ := h.exists_isVirtualDiagonal hC
  exact hM.exists_eq_dualAction_sub_dualAction hL hR hLR D hD

end Derivation

end TauCeti
