/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Algebra.SmoothFunctions
import scripts.DocRoles

set_option doc.verso true

/-!
# Post-composition of smooth maps with a continuous linear map

For a continuous $`\mathbb{k}`-linear map $`L : E' \to F'` between normed spaces, post-composition
with $`L` sends the $`C^n` maps $`M \to E'` to $`C^n` maps $`M \to F'`, linearly. This is the linear
analogue of Mathlib's {name}`ContMDiffMap.compLeftAddMonoidHom` and
{name}`ContMDiffMap.compLeftRingHom`.

## Main definitions

* {forward}`ContMDiffMap.compLeftLinearMap`: post-composition with $`L`, as a $`\mathbb{k}`-linear
  map from $`C^n⟮I, M; \mathcal{I}(\mathbb{k}, E'), E'⟯` to
  $`C^n⟮I, M; \mathcal{I}(\mathbb{k}, F'), F'⟯`.
-/

public section

open scoped Manifold

namespace ContMDiffMap

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners 𝕜 E H) (M : Type*) [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace 𝕜 F'] {n : WithTop ℕ∞}

/-- For a manifold {lean}`M` and a continuous linear map {lean}`L : E' →L[𝕜] F'`, the
left-composition-by-{lean}`L` linear map from {lean}`C^n⟮I, M; 𝓘(𝕜, E'), E'⟯` to
{lean}`C^n⟮I, M; 𝓘(𝕜, F'), F'⟯`. It is the linear analogue of
{name}`ContMDiffMap.compLeftAddMonoidHom`. -/
def compLeftLinearMap (L : E' →L[𝕜] F') :
    C^n⟮I, M; 𝓘(𝕜, E'), E'⟯ →ₗ[𝕜] C^n⟮I, M; 𝓘(𝕜, F'), F'⟯ where
  toFun f := ⟨L ∘ f, L.contMDiff.comp f.contMDiff⟩
  map_add' f g := ext fun x ↦ map_add L (f x) (g x)
  map_smul' c f := ext fun x ↦ map_smul L c (f x)

variable {I M}

@[simp]
theorem compLeftLinearMap_apply (L : E' →L[𝕜] F') (f : C^n⟮I, M; 𝓘(𝕜, E'), E'⟯) (x : M) :
    compLeftLinearMap I M L f x = L (f x) :=
  (rfl)

end ContMDiffMap
