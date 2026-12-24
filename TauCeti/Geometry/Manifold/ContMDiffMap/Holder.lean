/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.ContMDiffMap
public import TauCeti.Geometry.Manifold.ContMDiff.Holder.Comp.PositiveOrder
import scripts.DocRoles

set_option doc.verso true

/-!
# Bundled $`C^{k,\alpha}` maps between manifolds

{forward}`TauCeti.ContMDiffHolderMap`, applied to $`I, J, M, N, k, \alpha` and written
$`C^{k, \alpha}\lgroup I, M; J, N\rgroup` under {syntax command}`open scoped TauCeti.HolderMap`, is
the type of maps $`M \to N` that are $`C^{k,\alpha}`
({name}`TauCeti.ContMDiffHolder`). It comes with the coercion to functions and extensionality, the
coercion to continuous maps
({forward (full := TauCeti.ContMDiffHolderMap.toContinuousMap)}`ContMDiffHolderMap.toContinuousMap`),
the forgetful map to the $`C^k` maps $`C^k\lgroup I, M; J, N\rgroup`
({forward (full := TauCeti.ContMDiffHolderMap.toContMDiffMap)}`ContMDiffHolderMap.toContMDiffMap`),
the identity ({forward (full := TauCeti.ContMDiffHolderMap.id)}`ContMDiffHolderMap.id`, for
$`\alpha \le 1`) and, for $`1 \le k` and $`\alpha \le 1`, the composite
({forward (full := TauCeti.ContMDiffHolderMap.comp)}`ContMDiffHolderMap.comp`), which uses
{name}`TauCeti.ContMDiffHolder.comp`. For $`k = 0` and $`0 < \alpha < 1` the composite of two
$`\alpha`-Hölder maps is in general only $`\alpha^2`-Hölder, so no composite is defined there.
-/

@[expose] public section

open scoped ContDiff Manifold NNReal

namespace TauCeti

variable {E E' E'' H H' H'' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup E''] [NormedSpace ℝ E'']
  [TopologicalSpace H] [TopologicalSpace H'] [TopologicalSpace H'']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'} {K : ModelWithCorners ℝ E'' H''}
  {M N P : Type*} [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace H' N]
  [TopologicalSpace P] [ChartedSpace H'' P] {k : ℕ} {α : ℝ≥0}

variable (I J M N k α) in
/-- The type of $`C^{k,\alpha}` maps from {lean}`M` to {lean}`N`. -/
structure ContMDiffHolderMap where
  /-- The underlying map. -/
  toFun : M → N
  /-- The map is $`C^{k,\alpha}`. -/
  contMDiffHolder_toFun : ContMDiffHolder I J k α toFun

@[inherit_doc]
scoped[TauCeti.HolderMap] notation "C^{" k ", " α "}⟮" I ", " M "; " J ", " N "⟯" =>
  TauCeti.ContMDiffHolderMap I J M N k α

open scoped TauCeti.HolderMap

namespace ContMDiffHolderMap

instance instFunLike : FunLike C^{k, α}⟮I, M; J, N⟯ M N where
  coe := toFun
  coe_injective f g h := by cases f; cases g; congr

/-- A $`C^{k,\alpha}` map is $`C^{k,\alpha}`. -/
protected theorem contMDiffHolder (f : C^{k, α}⟮I, M; J, N⟯) : ContMDiffHolder I J k α f :=
  f.contMDiffHolder_toFun

/-- A $`C^{k,\alpha}` map is $`C^k`. -/
protected theorem contMDiff (f : C^{k, α}⟮I, M; J, N⟯) : ContMDiff I J k f :=
  f.contMDiffHolder.contMDiff

/-- A $`C^{k,\alpha}` map is continuous. -/
protected theorem continuous (f : C^{k, α}⟮I, M; J, N⟯) : Continuous f :=
  f.contMDiff.continuous

instance instContinuousMapClass : ContinuousMapClass C^{k, α}⟮I, M; J, N⟯ M N where
  map_continuous f := f.continuous

/-- The coercion of a map built from a function is that function. -/
@[simp] theorem coe_mk (f : M → N) (hf : ContMDiffHolder I J k α f) :
    ⇑(⟨f, hf⟩ : C^{k, α}⟮I, M; J, N⟯) = f :=
  rfl

/-- $`C^{k,\alpha}` maps are determined by their underlying functions. -/
theorem coe_injective : Function.Injective (fun f : C^{k, α}⟮I, M; J, N⟯ ↦ (f : M → N)) :=
  DFunLike.coe_injective

/-- Two $`C^{k,\alpha}` maps that agree at every point are equal. -/
@[ext] theorem ext {f g : C^{k, α}⟮I, M; J, N⟯} (h : ∀ x, f x = g x) : f = g :=
  DFunLike.ext _ _ h

/-- The underlying continuous map of a $`C^{k,\alpha}` map. -/
def toContinuousMap (f : C^{k, α}⟮I, M; J, N⟯) : C(M, N) :=
  ⟨f, f.continuous⟩

/-- The underlying continuous map has the same coercion. -/
@[simp] theorem coe_toContinuousMap (f : C^{k, α}⟮I, M; J, N⟯) : ⇑f.toContinuousMap = f :=
  rfl

/-- The underlying $`C^k` map of a $`C^{k,\alpha}` map. -/
def toContMDiffMap (f : C^{k, α}⟮I, M; J, N⟯) : C^k⟮I, M; J, N⟯ :=
  ⟨f, f.contMDiff⟩

/-- The underlying $`C^k` map has the same coercion. -/
@[simp] theorem coe_toContMDiffMap (f : C^{k, α}⟮I, M; J, N⟯) : ⇑f.toContMDiffMap = f :=
  rfl

/-- The forgetful map to $`C^k` maps is injective. -/
theorem toContMDiffMap_injective :
    Function.Injective (toContMDiffMap : C^{k, α}⟮I, M; J, N⟯ → C^k⟮I, M; J, N⟯) :=
  fun _ _ h ↦ ext fun x ↦ congrArg (fun u : C^k⟮I, M; J, N⟯ ↦ u x) h

variable (I M k) in
/-- The identity of {lean}`M` as a $`C^{k,\alpha}` map, for $`\alpha \le 1`. -/
protected def id (hα : α ≤ 1) : C^{k, α}⟮I, M; I, M⟯ :=
  ⟨id, contMDiffHolder_id hα⟩

/-- The identity $`C^{k,\alpha}` map is the identity map. -/
@[simp] theorem coe_id (hα : α ≤ 1) : ⇑(ContMDiffHolderMap.id I M k hα) = id :=
  rfl

/-- The underlying $`C^k` map of the identity is the identity $`C^k` map. -/
@[simp] theorem toContMDiffMap_id (hα : α ≤ 1) :
    (ContMDiffHolderMap.id I M k hα).toContMDiffMap = ContMDiffMap.id :=
  rfl

/-- The composite of two $`C^{k,\alpha}` maps, for $`1 \le k` and $`\alpha \le 1`. -/
def comp (hk : 1 ≤ k) (hα : α ≤ 1) (g : C^{k, α}⟮J, N; K, P⟯) (f : C^{k, α}⟮I, M; J, N⟯) :
    C^{k, α}⟮I, M; K, P⟯ :=
  ⟨g ∘ f, g.contMDiffHolder.comp hk hα f.contMDiffHolder⟩

/-- The composite $`C^{k,\alpha}` map is the composite map. -/
@[simp] theorem coe_comp (hk : 1 ≤ k) (hα : α ≤ 1) (g : C^{k, α}⟮J, N; K, P⟯)
    (f : C^{k, α}⟮I, M; J, N⟯) : ⇑(g.comp hk hα f) = g ∘ f :=
  rfl

/-- Evaluating a composite. -/
theorem comp_apply (hk : 1 ≤ k) (hα : α ≤ 1) (g : C^{k, α}⟮J, N; K, P⟯)
    (f : C^{k, α}⟮I, M; J, N⟯) (x : M) : g.comp hk hα f x = g (f x) :=
  rfl

/-- Composing with the identity on the left does nothing. -/
@[simp] theorem id_comp (hk : 1 ≤ k) (hα : α ≤ 1) (f : C^{k, α}⟮I, M; J, N⟯) :
    (ContMDiffHolderMap.id J N k hα).comp hk hα f = f :=
  rfl

/-- Composing with the identity on the right does nothing. -/
@[simp] theorem comp_id (hk : 1 ≤ k) (hα : α ≤ 1) (f : C^{k, α}⟮I, M; J, N⟯) :
    f.comp hk hα (ContMDiffHolderMap.id I M k hα) = f :=
  rfl

/-- Composition is associative. -/
theorem comp_assoc {E''' H''' Q : Type*} [NormedAddCommGroup E'''] [NormedSpace ℝ E''']
    [TopologicalSpace H'''] {L : ModelWithCorners ℝ E''' H'''} [TopologicalSpace Q]
    [ChartedSpace H''' Q] (hk : 1 ≤ k) (hα : α ≤ 1) (h : C^{k, α}⟮K, P; L, Q⟯)
    (g : C^{k, α}⟮J, N; K, P⟯) (f : C^{k, α}⟮I, M; J, N⟯) :
    (h.comp hk hα g).comp hk hα f = h.comp hk hα (g.comp hk hα f) :=
  rfl

/-- The underlying $`C^k` map of a composite is the composite of the underlying $`C^k` maps. -/
@[simp] theorem toContMDiffMap_comp (hk : 1 ≤ k) (hα : α ≤ 1) (g : C^{k, α}⟮J, N; K, P⟯)
    (f : C^{k, α}⟮I, M; J, N⟯) :
    (g.comp hk hα f).toContMDiffMap = g.toContMDiffMap.comp f.toContMDiffMap :=
  rfl

end ContMDiffHolderMap

end TauCeti
