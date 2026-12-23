/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import TauCeti.Analysis.Normed.Operator.LinearPMap.ProdLp
import scripts.DocRoles

set_option doc.verso true

/-!
# The adjoint of $`x \mapsto (f x, g x)` into a Hilbert direct sum

For densely defined partial linear maps $`f` from $`E` to $`E'` and $`g` from $`E` to $`F'` between
inner product spaces, let $`T`, given by {name}`LinearPMap.withLpProd` of $`f`, $`2` and $`g`, be
the partial linear map $`x \mapsto (f x, g x)` into the Hilbert direct sum
{forward_lean}`WithLp 2 (E' × F')`, on $`\operatorname{dom}(f) \cap \operatorname{dom}(g)`. Pairing
with $`T` splits into the two components,
$`\langle (a, b), T(x) \rangle = \langle a, f(x) \rangle + \langle b, g(x) \rangle`. Hence
$`\operatorname{dom}(f^\dagger) \times \operatorname{dom}(g^\dagger)` lies in the domain of
$`T^\dagger`, and when $`\operatorname{dom}(f) \cap \operatorname{dom}(g)` is dense, $`T^\dagger`
acts there by $`(a, b) \mapsto f^\dagger(a) + g^\dagger(b)`.

The domain of $`T^\dagger` can be strictly larger than
$`\operatorname{dom}(f^\dagger) \times \operatorname{dom}(g^\dagger)`. For the operator
$`u \mapsto (d_0^\dagger(u), d_1(u))` of a Hilbert complex the two agree, which is how the Laplacian
of a Hilbert complex is shown to be self-adjoint.

## Main results

* {forward}`LinearPMap.inner_toLp_withLpProd_apply`:
  $`\langle (a, b), T(x) \rangle = \langle a, f(x) \rangle + \langle b, g(x) \rangle`.
* {forward}`LinearPMap.toLp_mem_adjoint_withLpProd_domain`:
  $`\operatorname{dom}(f^\dagger) \times \operatorname{dom}(g^\dagger)` lies in
  $`\operatorname{dom}(T^\dagger)`.
* {forward}`LinearPMap.adjoint_withLpProd_apply_toLp`: on
  $`\operatorname{dom}(f^\dagger) \times \operatorname{dom}(g^\dagger)`,
  $`T^\dagger(a, b) = f^\dagger(a) + g^\dagger(b)`.
-/

public section

open scoped LinearPMap

namespace LinearPMap

variable {𝕜 E E' F' : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup E'] [InnerProductSpace 𝕜 E']
  [NormedAddCommGroup F'] [InnerProductSpace 𝕜 F']
  {f : E →ₗ.[𝕜] E'} {g : E →ₗ.[𝕜] F'}

local notation "⟪" x ", " y "⟫" => inner 𝕜 x y

/-- Pairing with $`x \mapsto (f x, g x)` in the Hilbert direct sum splits into the two components:
$`\langle (a, b), (f(x), g(x)) \rangle = \langle a, f(x) \rangle + \langle b, g(x) \rangle`. -/
theorem inner_toLp_withLpProd_apply (a : E') (b : F') (x : (f.withLpProd 2 g).domain) :
    ⟪WithLp.toLp 2 (a, b), f.withLpProd 2 g x⟫ =
      ⟪a, f ⟨x, withLpProd_domain_le_left x.property⟩⟫ +
        ⟪b, g ⟨x, withLpProd_domain_le_right x.property⟩⟫ := by
  rw [WithLp.prod_inner_apply, withLpProd_apply, WithLp.ofLp_toLp, WithLp.ofLp_toLp]

variable [CompleteSpace E]

/-- For densely defined {lean}`f` and {lean}`g`, the pairs $`(a, b)` with
$`a \in \operatorname{dom}(f^\dagger)` and $`b \in \operatorname{dom}(g^\dagger)` lie in the domain
of the adjoint of $`x \mapsto (f x, g x)`. -/
theorem toLp_mem_adjoint_withLpProd_domain (hf : Dense (f.domain : Set E))
    (hg : Dense (g.domain : Set E)) {a : E'} {b : F'} (ha : a ∈ f†.domain) (hb : b ∈ g†.domain) :
    WithLp.toLp 2 (a, b) ∈ (f.withLpProd 2 g)†.domain := by
  refine mem_adjoint_domain_of_exists _ ⟨f† ⟨a, ha⟩ + g† ⟨b, hb⟩, fun x ↦ ?_⟩
  rw [inner_add_left, inner_toLp_withLpProd_apply]
  exact congrArg₂ (· + ·)
    (adjoint_isFormalAdjoint hf ⟨a, ha⟩ ⟨x, withLpProd_domain_le_left x.property⟩)
    (adjoint_isFormalAdjoint hg ⟨b, hb⟩ ⟨x, withLpProd_domain_le_right x.property⟩)

/-- When $`\operatorname{dom}(f) \cap \operatorname{dom}(g)` is dense, the adjoint of
$`x \mapsto (f x, g x)` acts on
$`\operatorname{dom}(f^\dagger) \times \operatorname{dom}(g^\dagger)` by
$`(a, b) \mapsto f^\dagger(a) + g^\dagger(b)`. -/
theorem adjoint_withLpProd_apply_toLp (hfg : Dense ((f.withLpProd 2 g).domain : Set E))
    {a : E'} {b : F'} (ha : a ∈ f†.domain) (hb : b ∈ g†.domain) :
    (f.withLpProd 2 g)† ⟨WithLp.toLp 2 (a, b), toLp_mem_adjoint_withLpProd_domain
        (hfg.mono withLpProd_domain_le_left) (hfg.mono withLpProd_domain_le_right) ha hb⟩ =
      f† ⟨a, ha⟩ + g† ⟨b, hb⟩ := by
  refine adjoint_apply_eq hfg _ fun x ↦ ?_
  rw [inner_add_left, inner_toLp_withLpProd_apply]
  exact congrArg₂ (· + ·)
    (adjoint_isFormalAdjoint (hfg.mono withLpProd_domain_le_left) ⟨a, ha⟩
      ⟨x, withLpProd_domain_le_left x.property⟩)
    (adjoint_isFormalAdjoint (hfg.mono withLpProd_domain_le_right) ⟨b, hb⟩
      ⟨x, withLpProd_domain_le_right x.property⟩)

end LinearPMap
