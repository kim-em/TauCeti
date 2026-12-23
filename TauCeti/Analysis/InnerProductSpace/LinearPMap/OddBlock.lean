/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.LinearPMap.HermitianDilation
import TauCeti.Analysis.InnerProductSpace.LinearPMap.SelfAdjoint
import TauCeti.Analysis.InnerProductSpace.LinearPMap.SelfAdjointMaximal
import scripts.DocRoles

set_option doc.verso true

/-!
# Odd self-adjoint operators are Hermitian dilations

Let $`D` be an operator on the Hilbert direct sum $`E \oplus F` ({forward_lean}`WithLp 2 (E × F)`),
and grade $`E \oplus F` by $`\Gamma = 1 \oplus -1`, so that $`E` is the even and $`F` the odd
summand. The _even-to-odd block_ of $`D` ({forward}`LinearPMap.evenToOddBlock`) is the operator
$`x \mapsto (D (x, 0))_2` from $`E` to $`F`, defined on the $`x` with $`(x, 0)` in the domain of
$`D`.

If $`D` is self-adjoint and odd for $`\Gamma`, that is $`D` anticommutes with $`\Gamma` (if
$`D u = w` then $`D(\Gamma u) = -\Gamma w`), then $`D` is the Hermitian dilation
$`\begin{pmatrix} 0 & K^\dagger \\ K & 0 \end{pmatrix}` of its even-to-odd block $`K`
({forward}`LinearPMap.eq_hermitianDilation_evenToOddBlock`). Conversely the even-to-odd block of a
Hermitian dilation $`D_T` is $`T` ({forward}`LinearPMap.evenToOddBlock_hermitianDilation`), so $`K`
is the only operator whose Hermitian dilation is $`D`.

The proof splits the graph of $`D`. Since $`D` is odd, the graph is invariant under
$`(u, w) \mapsto (\Gamma u, -\Gamma w)`, so with $`(u, w)` it contains the halves of the sum and the
difference of these two points, $`((u_1, 0), (0, w_2))` and $`((0, u_2), (w_1, 0))`. The first says
that $`D` maps the even part of $`u` to the odd part of $`w`, by $`K`; the second, with the symmetry
of $`D`, that the odd part $`u_2` lies in the domain of $`K^\dagger`, with $`K^\dagger u_2 = w_1`.
So $`D \le D_K`, and a self-adjoint operator has no proper symmetric extension
({name}`LinearPMap.eq_of_le_of_isFormalAdjoint`).

## Main declarations

* {forward}`LinearPMap.evenToOddBlock`: the even-to-odd block $`x \mapsto (D (x, 0))_2` of an
  operator on $`E \oplus F`.
* {forward}`LinearPMap.mem_graph_evenToOddBlock_iff`: for odd $`D`, $`K x = y` exactly when
  $`D(x, 0) = (0, y)`.
* {forward}`LinearPMap.eq_hermitianDilation_evenToOddBlock`: a self-adjoint operator odd for
  $`1 \oplus -1` is the Hermitian dilation of its even-to-odd block.
* {forward}`LinearPMap.evenToOddBlock_hermitianDilation`: the even-to-odd block of $`D_T` is $`T`.
-/

public section

noncomputable section

open scoped InnerProductSpace LinearPMap

namespace LinearPMap

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

/-- The _even-to-odd block_ of an operator {lean}`D` on the direct sum $`E \oplus F`: the operator
$`x \mapsto (D (x, 0))_2` from {lean}`E` to {lean}`F`, defined on the $`x` with $`(x, 0)` in the
domain of {lean}`D`. When {lean}`D` is self-adjoint and odd for the grading $`1 \oplus -1`,
{lean}`D` is the Hermitian dilation of this block
({forward}`LinearPMap.eq_hermitianDilation_evenToOddBlock`). -/
def evenToOddBlock (D : WithLp 2 (E × F) →ₗ.[𝕜] WithLp 2 (E × F)) : E →ₗ.[𝕜] F where
  domain := D.domain.comap
    ((WithLp.linearEquiv 2 𝕜 (E × F)).symm.toLinearMap ∘ₗ LinearMap.inl 𝕜 E F)
  toFun := LinearMap.snd 𝕜 E F ∘ₗ (WithLp.linearEquiv 2 𝕜 (E × F)).toLinearMap ∘ₗ D.toFun ∘ₗ
    ((WithLp.linearEquiv 2 𝕜 (E × F)).symm.toLinearMap ∘ₗ LinearMap.inl 𝕜 E F).restrict
      fun _ hx ↦ hx

variable {D : WithLp 2 (E × F) →ₗ.[𝕜] WithLp 2 (E × F)}

/-- A vector {lean}`x` lies in the domain of the even-to-odd block of {lean}`D` exactly when
$`(x, 0)` lies in the domain of {lean}`D`. -/
@[simp]
theorem mem_evenToOddBlock_domain {x : E} :
    x ∈ D.evenToOddBlock.domain ↔ WithLp.toLp 2 (x, (0 : F)) ∈ D.domain :=
  Iff.rfl

/-- The even-to-odd block sends {lean}`x` to the second component of $`D(x, 0)`. -/
theorem evenToOddBlock_apply (x : D.evenToOddBlock.domain) :
    D.evenToOddBlock x =
      (D ⟨WithLp.toLp 2 ((x : E), (0 : F)), mem_evenToOddBlock_domain.1 x.property⟩).snd :=
  (rfl)

/-- *Splitting the graph of an odd operator.* If {lean}`D` anticommutes with $`\Gamma = 1 \oplus -1`
and $`D u = w`, then $`D (u_1, 0) = (0, w_2)` and $`D (0, u_2) = (w_1, 0)`. -/
theorem mem_graph_of_mem_graph_of_odd
    (hodd : ∀ {u w : WithLp 2 (E × F)}, (u, w) ∈ D.graph →
      ((ContinuousLinearMap.id 𝕜 E).withLpProdMap 2 (-ContinuousLinearMap.id 𝕜 F) u,
        -(ContinuousLinearMap.id 𝕜 E).withLpProdMap 2 (-ContinuousLinearMap.id 𝕜 F) w) ∈ D.graph)
    {u w : WithLp 2 (E × F)} (h : (u, w) ∈ D.graph) :
    (WithLp.toLp 2 (u.fst, (0 : F)), WithLp.toLp 2 ((0 : E), w.snd)) ∈ D.graph ∧
      (WithLp.toLp 2 ((0 : E), u.snd), WithLp.toLp 2 (w.fst, (0 : F))) ∈ D.graph := by
  have h' := hodd h
  constructor
  · convert D.graph.smul_mem (2⁻¹ : 𝕜) (D.graph.add_mem h h') using 1
    refine Prod.ext (WithLp.ofLp_injective 2 (Prod.ext ?_ ?_))
      (WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)) <;>
      simp [ContinuousLinearMap.withLpProdMap_apply] <;> module
  · convert D.graph.smul_mem (2⁻¹ : 𝕜) (D.graph.sub_mem h h') using 1
    refine Prod.ext (WithLp.ofLp_injective 2 (Prod.ext ?_ ?_))
      (WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)) <;>
      simp [ContinuousLinearMap.withLpProdMap_apply] <;> module

/-- *The graph of the even-to-odd block.* For {lean}`D` odd for $`1 \oplus -1`, the even-to-odd
block sends {lean}`x` to {lean}`y` exactly when $`D(x, 0) = (0, y)`. -/
theorem mem_graph_evenToOddBlock_iff
    (hodd : ∀ {u w : WithLp 2 (E × F)}, (u, w) ∈ D.graph →
      ((ContinuousLinearMap.id 𝕜 E).withLpProdMap 2 (-ContinuousLinearMap.id 𝕜 F) u,
        -(ContinuousLinearMap.id 𝕜 E).withLpProdMap 2 (-ContinuousLinearMap.id 𝕜 F) w) ∈ D.graph)
    {x : E} {y : F} :
    (x, y) ∈ D.evenToOddBlock.graph ↔
      (WithLp.toLp 2 (x, (0 : F)), WithLp.toLp 2 ((0 : E), y)) ∈ D.graph := by
  constructor
  · rintro hxy
    obtain ⟨x', rfl, rfl⟩ := (mem_graph_iff _).1 hxy
    simpa [evenToOddBlock_apply] using
      (mem_graph_of_mem_graph_of_odd hodd (D.mem_graph ⟨_, x'.property⟩)).1
  · intro h
    have hx : x ∈ D.evenToOddBlock.domain :=
      mem_evenToOddBlock_domain.2 (mem_domain_of_mem_graph h)
    refine (image_iff hx).1 ?_
    rw [evenToOddBlock_apply, ← (image_iff (mem_domain_of_mem_graph h)).2 h]
    simp

/-- The even-to-odd block of a densely defined operator odd for $`1 \oplus -1` is densely defined:
the first components of the vectors of the domain of {lean}`D` lie in its domain. -/
theorem dense_evenToOddBlock_domain
    (hodd : ∀ {u w : WithLp 2 (E × F)}, (u, w) ∈ D.graph →
      ((ContinuousLinearMap.id 𝕜 E).withLpProdMap 2 (-ContinuousLinearMap.id 𝕜 F) u,
        -(ContinuousLinearMap.id 𝕜 E).withLpProdMap 2 (-ContinuousLinearMap.id 𝕜 F) w) ∈ D.graph)
    (hD : Dense (D.domain : Set (WithLp 2 (E × F)))) :
    Dense (D.evenToOddBlock.domain : Set E) := by
  have himage : Dense ((fun u : WithLp 2 (E × F) ↦ u.fst) '' D.domain) :=
    (Function.Surjective.denseRange fun x ↦ ⟨WithLp.toLp 2 (x, (0 : F)), rfl⟩).dense_image
      (by fun_prop) hD
  refine himage.mono ?_
  rintro _ ⟨u, hu, rfl⟩
  exact mem_evenToOddBlock_domain.2 (mem_domain_of_mem_graph
    (mem_graph_of_mem_graph_of_odd hodd (D.mem_graph ⟨u, hu⟩)).1)

variable [CompleteSpace E] [CompleteSpace F]

/-- For {lean}`D` self-adjoint and odd for $`1 \oplus -1`, if $`D(0, y) = (a, 0)` then {lean}`y`
lies in the domain of the adjoint of the even-to-odd block $`K`, and $`K^\dagger y = a`. -/
theorem mem_graph_adjoint_evenToOddBlock_of_mem_graph (hD : IsSelfAdjoint D)
    (hodd : ∀ {u w : WithLp 2 (E × F)}, (u, w) ∈ D.graph →
      ((ContinuousLinearMap.id 𝕜 E).withLpProdMap 2 (-ContinuousLinearMap.id 𝕜 F) u,
        -(ContinuousLinearMap.id 𝕜 E).withLpProdMap 2 (-ContinuousLinearMap.id 𝕜 F) w) ∈ D.graph)
    {y : F} {a : E} (h : (WithLp.toLp 2 ((0 : E), y), WithLp.toLp 2 (a, (0 : F))) ∈ D.graph) :
    (y, a) ∈ D.evenToOddBlock†.graph := by
  -- `⟪a, x⟫ = ⟪D (0, y), (x, 0)⟫ = ⟪(0, y), D (x, 0)⟫ = ⟪y, K x⟫` by the symmetry of `D`.
  have hinner (x : D.evenToOddBlock.domain) : ⟪a, (x : E)⟫_𝕜 = ⟪y, D.evenToOddBlock x⟫_𝕜 := by
    have hx := (mem_graph_evenToOddBlock_iff hodd).1 (D.evenToOddBlock.mem_graph x)
    obtain ⟨p, hp, hDp⟩ := (mem_graph_iff _).1 h
    obtain ⟨q, hq, hDq⟩ := (mem_graph_iff _).1 hx
    have hsym := hD.isFormalAdjoint p q
    rw [hDp, hDq, hp, hq] at hsym
    simpa [WithLp.prod_inner_apply] using hsym
  have hy : y ∈ D.evenToOddBlock†.domain := mem_adjoint_domain_of_exists y ⟨a, hinner⟩
  refine (image_iff hy).1 ?_
  exact (adjoint_apply_eq (dense_evenToOddBlock_domain hodd hD.dense_domain) ⟨y, hy⟩ hinner).symm

/-- *An odd self-adjoint operator is a Hermitian dilation.* A self-adjoint operator {lean}`D` on
$`E \oplus F` which anticommutes with the grading $`\Gamma = 1 \oplus -1` (if $`D u = w` then
$`D(\Gamma u) = -\Gamma w`) is the Hermitian dilation
$`\begin{pmatrix} 0 & K^\dagger \\ K & 0 \end{pmatrix}` of its even-to-odd block
$`K : x \mapsto (D (x, 0))_2`. -/
theorem eq_hermitianDilation_evenToOddBlock (hD : IsSelfAdjoint D)
    (hodd : ∀ {u w : WithLp 2 (E × F)}, (u, w) ∈ D.graph →
      ((ContinuousLinearMap.id 𝕜 E).withLpProdMap 2 (-ContinuousLinearMap.id 𝕜 F) u,
        -(ContinuousLinearMap.id 𝕜 E).withLpProdMap 2 (-ContinuousLinearMap.id 𝕜 F) w) ∈ D.graph) :
    D = D.evenToOddBlock.hermitianDilation := by
  refine eq_of_le_of_isFormalAdjoint hD
    (isFormalAdjoint_hermitianDilation (dense_evenToOddBlock_domain hodd hD.dense_domain))
    (le_of_le_graph fun z hz ↦ ?_)
  obtain ⟨h₁, h₂⟩ := mem_graph_of_mem_graph_of_odd hodd hz
  exact mem_graph_hermitianDilation_iff.2 ⟨(mem_graph_evenToOddBlock_iff hodd).2 h₁,
    mem_graph_adjoint_evenToOddBlock_of_mem_graph hD hodd h₂⟩

omit [CompleteSpace F] in
/-- *The even-to-odd block of a Hermitian dilation.* The even-to-odd block of
$`D_T = \begin{pmatrix} 0 & T^\dagger \\ T & 0 \end{pmatrix}` is {lean}`T`, so {lean}`T` is
determined by its Hermitian dilation. -/
@[simp]
theorem evenToOddBlock_hermitianDilation (T : E →ₗ.[𝕜] F) :
    T.hermitianDilation.evenToOddBlock = T := by
  refine eq_of_eq_graph (Submodule.ext fun p ↦ ?_)
  rw [mem_graph_evenToOddBlock_iff withLpProdMap_id_neg_mem_graph_hermitianDilation,
    mem_graph_hermitianDilation_iff]
  simp

end LinearPMap
