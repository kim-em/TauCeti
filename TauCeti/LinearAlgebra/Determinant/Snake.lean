/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.SnakeLemma
public import TauCeti.LinearAlgebra.Determinant.DirectSum.LinearMap
import scripts.DocRoles

set_option doc.verso true

/-!
# The determinant line of a map of short exact sequences

Consider a commutative diagram of vector spaces whose rows are short exact,
```
0 → M₁ -f₁→ M₂ -f₂→ M₃ → 0
    |       |       |
    i₁      i₂      i₃
    ↓       ↓       ↓
0 → N₁ -g₁→ N₂ -g₂→ N₃ → 0
```
and in which the outer vertical maps have finite-dimensional kernels and cokernels. The snake
lemma gives the six-term exact sequence

$`0 \to \ker i_1 \to \ker i_2 \to \ker i_3 \to \operatorname{coker}(i_1) \to \operatorname{coker}(i_2) \to \operatorname{coker}(i_3) \to 0`

of {module}`TauCeti.Algebra.Module.SnakeLemma`, whose alternating sum of dimensions is the
additivity of the index,
$`\operatorname{index}(i_2) = \operatorname{index}(i_1) + \operatorname{index}(i_3)`
({name}`LinearMap.index_eq_add_of_exact`). Its determinant lines give the finer, canonical statement

$`\det i_2 \simeq \det i_1 \otimes \det i_3`

for the determinant lines $`\det(i) = \det(\ker i) \otimes (\det(\operatorname{coker}(i)))^*`
({name}`LinearMap.detLine`), with no choice of bases, complements or splittings of the rows
({forward}`LinearMap.detLineEquivOfExact`). This is {name}`TauCeti.detLineSixTermEquiv` for the
snake sequence. Its value on exterior products is {forward}`LinearMap.detLineEquivOfExact_tmul`.

For Fredholm operators this is the isomorphism of determinant lines attached to an exact triple of
operators $`0 \to i_1 \to i_2 \to i_3 \to 0`: orientations of the determinant lines of $`i_1` and
$`i_3` orient that of $`i_2`.

For a direct sum {name}`LinearMap.prodMap` of $`f` and $`g`, with the split rows
$`0 \to M \to M \times M' \to M' \to 0` and $`0 \to N \to N \times N' \to N' \to 0`, the connecting
map vanishes and the isomorphism is the direct-sum isomorphism {name}`LinearMap.detLineProdMapEquiv`
up to the sign $`(-1)^{\dim(\operatorname{coker}(f)) \cdot \dim(\ker g)}`
({forward}`LinearMap.detLineEquivOfExact_prodMap`). The sign is the Koszul sign that
{name}`LinearMap.detLineProdMapEquiv` pays to move $`(\det(\operatorname{coker}(f)))^*` past
$`\det(\ker g)`; the snake sequence never moves them.

## Main declarations

* {forward}`LinearMap.detLineEquivOfExact`: the isomorphism
  $`\det i_2 \simeq \det i_1 \otimes \det i_3`.
* {forward}`LinearMap.detLineEquivOfExact_tmul`: its value on exterior products.
* {forward}`LinearMap.detLineEquivOfExact_prodMap`: its comparison with
  {name}`LinearMap.detLineProdMapEquiv` for direct sums.

## References

* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, 2nd ed., AMS
  Colloquium Publications *52*, 2012, Appendix A.2 (determinant lines of exact sequences).
* A. Zinger, *The determinant line bundle for Fredholm operators: construction, properties,
  and classification*, Math. Scand. *118* (2016), 203–268, arXiv:1304.6368 (the isomorphisms
  attached to exact triples of Fredholm operators).
-/

public section

noncomputable section

open Function Module TensorProduct

namespace LinearMap

variable {K : Type*} [Field K]

section Snake

variable {M₁ M₂ M₃ N₁ N₂ N₃ : Type*}
  [AddCommGroup M₁] [Module K M₁] [AddCommGroup M₂] [Module K M₂] [AddCommGroup M₃] [Module K M₃]
  [AddCommGroup N₁] [Module K N₁] [AddCommGroup N₂] [Module K N₂] [AddCommGroup N₃] [Module K N₃]
  {f₁ : M₁ →ₗ[K] M₂} {f₂ : M₂ →ₗ[K] M₃} {g₁ : N₁ →ₗ[K] N₂} {g₂ : N₂ →ₗ[K] N₃}
  {i₁ : M₁ →ₗ[K] N₁} {i₂ : M₂ →ₗ[K] N₂} {i₃ : M₃ →ₗ[K] N₃}
  [FiniteDimensional K (ker i₁)] [FiniteDimensional K (ker i₃)]
  [FiniteDimensional K (N₁ ⧸ range i₁)] [FiniteDimensional K (N₃ ⧸ range i₃)]

/-- *The determinant line of a map of short exact sequences.* For a commutative diagram
$`g_1 \circ i_1 = i_2 \circ f_1`, $`g_2 \circ i_2 = i_3 \circ f_2` whose rows
$`0 \to M_1 \to M_2 \to M_3 \to 0` and $`0 \to N_1 \to N_2 \to N_3 \to 0` are short exact, and whose
outer vertical maps have finite-dimensional kernels and cokernels, the canonical isomorphism
$`\det i_2 \simeq \det i_1 \otimes \det i_3` of determinant lines. It is
{name}`TauCeti.detLineSixTermEquiv` for the snake sequence
$`0 \to \ker i_1 \to \ker i_2 \to \ker i_3 \to \operatorname{coker}(i_1) \to \operatorname{coker}(i_2) \to \operatorname{coker}(i_3) \to 0`;
its value on exterior products is {forward}`LinearMap.detLineEquivOfExact_tmul`. -/
def detLineEquivOfExact (hf : Exact f₁ f₂) (hg : Exact g₁ g₂) (hf₁ : Injective f₁)
    (hf₂ : Surjective f₂) (hg₁ : Injective g₁) (hg₂ : Surjective g₂)
    (h₁ : g₁ ∘ₗ i₁ = i₂ ∘ₗ f₁) (h₂ : g₂ ∘ₗ i₂ = i₃ ∘ₗ f₂) :
    i₂.detLine ≃ₗ[K] i₁.detLine ⊗[K] i₃.detLine :=
  have := finiteDimensional_coker₂_of_finiteDimensional_coker₁₃ hg hf₂ h₁ h₂
  TauCeti.detLineSixTermEquiv (injective_restrict hf₁ fun _ ↦ map_mem_ker_of_comp_eq f₁ h₁)
    (hf.restrict_ker hg₁ h₁ h₂) (hf.restrict_ker_snakeδ hg hf₂ hg₁ h₁ h₂)
    (hf.snakeδ_mapQ_range hg hf₂ hg₁ h₁ h₂) (hg.mapQ_range hf₂ h₁ h₂)
    (Submodule.mapQ_surjective _ _ g₂ (range_le_comap_range_of_comp_eq h₂) hg₂)

/-- *The value of {name}`LinearMap.detLineEquivOfExact` on exterior products.* Choose {lean}`u`, a
family of $`\dim(\ker i_1)` vectors of {lean}`ker i₁`, and families {lean}`v`, {lean}`w`, {lean}`x`
and {lean}`y` in {lean}`ker i₂`, {lean}`ker i₃`, $`\operatorname{coker}(i_1)` and
$`\operatorname{coker}(i_2)` whose images complete them along the snake sequence
$`0 \to \ker i_1 \to \ker i_2 \to \ker i_3 \to \operatorname{coker}(i_1) \to \operatorname{coker}(i_2) \to \operatorname{coker}(i_3) \to 0`.
Let {lean}`β`, {lean}`γ`, {lean}`δ` and {lean}`ε` be the exterior products in {lean}`ker i₂`,
{lean}`ker i₃`, $`\operatorname{coker}(i_1)` and $`\operatorname{coker}(i_2)` of the images of
{lean}`u`, {lean}`v`, {lean}`w` and {lean}`x` followed by {lean}`v`, {lean}`w`, {lean}`x` and
{lean}`y`. If {lean}`ψ` takes the value $`1` at {lean}`δ` and {lean}`χ` takes the value $`1` at the
exterior product of the classes of {lean}`y` in $`\operatorname{coker}(i_3)`, then
$`\beta \otimes \varphi` goes to
$`\varphi \varepsilon \cdot ((\alpha \otimes \psi) \otimes (\gamma \otimes \chi))`, with $`\alpha`
the exterior product of {lean}`u`. -/
theorem detLineEquivOfExact_tmul (hf : Exact f₁ f₂) (hg : Exact g₁ g₂) (hf₁ : Injective f₁)
    (hf₂ : Surjective f₂) (hg₁ : Injective g₁) (hg₂ : Surjective g₂)
    (h₁ : g₁ ∘ₗ i₁ = i₂ ∘ₗ f₁) (h₂ : g₂ ∘ₗ i₂ = i₃ ∘ₗ f₂) (u : Fin (finrank K (ker i₁)) → ker i₁)
    (v : Fin (finrank K (range (f₂.restrict fun _ ↦ map_mem_ker_of_comp_eq f₂ h₂))) → ker i₂)
    (w : Fin (finrank K (range (hf.snakeδ hg hf₂ hg₁ h₁ h₂))) → ker i₃)
    (x : Fin (finrank K (range ((range i₁).mapQ (range i₂) g₁
      (range_le_comap_range_of_comp_eq h₁)))) → N₁ ⧸ range i₁)
    (y : Fin (finrank K (N₃ ⧸ range i₃)) → N₂ ⧸ range i₂)
    {β : TauCeti.detLine K (ker i₂)} (hβ : (β : ExteriorAlgebra K (ker i₂)) =
      ExteriorAlgebra.ιMulti K _
        (Fin.append ((f₁.restrict fun _ ↦ map_mem_ker_of_comp_eq f₁ h₁) ∘ u) v))
    {γ : TauCeti.detLine K (ker i₃)} (hγ : (γ : ExteriorAlgebra K (ker i₃)) =
      ExteriorAlgebra.ιMulti K _
        (Fin.append ((f₂.restrict fun _ ↦ map_mem_ker_of_comp_eq f₂ h₂) ∘ v) w))
    {δ : TauCeti.detLine K (N₁ ⧸ range i₁)} (hδ : (δ : ExteriorAlgebra K (N₁ ⧸ range i₁)) =
      ExteriorAlgebra.ιMulti K _ (Fin.append (hf.snakeδ hg hf₂ hg₁ h₁ h₂ ∘ w) x))
    {ε : TauCeti.detLine K (N₂ ⧸ range i₂)} (hε : (ε : ExteriorAlgebra K (N₂ ⧸ range i₂)) =
      ExteriorAlgebra.ιMulti K _ (Fin.append
        ((range i₁).mapQ (range i₂) g₁ (range_le_comap_range_of_comp_eq h₁) ∘ x) y))
    (φ : Dual K (TauCeti.detLine K (N₂ ⧸ range i₂)))
    {ψ : Dual K (TauCeti.detLine K (N₁ ⧸ range i₁))} (hψ : ψ δ = 1)
    {χ : Dual K (TauCeti.detLine K (N₃ ⧸ range i₃))}
    (hχ : χ (exteriorPower.ιMulti K _
      ((range i₂).mapQ (range i₃) g₂ (range_le_comap_range_of_comp_eq h₂) ∘ y)) = 1) :
    detLineEquivOfExact hf hg hf₁ hf₂ hg₁ hg₂ h₁ h₂ (β ⊗ₜ φ) =
      φ ε • ((exteriorPower.ιMulti K _ u ⊗ₜ ψ) ⊗ₜ (γ ⊗ₜ χ)) :=
  have := finiteDimensional_coker₂_of_finiteDimensional_coker₁₃ hg hf₂ h₁ h₂
  TauCeti.detLineSixTermEquiv_tmul _ _ _ _ _ _ u v w x y hβ hγ hδ hε φ hψ hχ

end Snake

section Prod

/-! ### Split sequences -/

variable {M N M' N' : Type*} [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
  [AddCommGroup M'] [Module K M'] [AddCommGroup N'] [Module K N'] (f : M →ₗ[K] N)
  (g : M' →ₗ[K] N') [FiniteDimensional K (ker f)] [FiniteDimensional K (ker g)]
  [FiniteDimensional K (N ⧸ range f)] [FiniteDimensional K (N' ⧸ range g)]

/-- *The value of {name}`LinearMap.detLineEquivOfExact` on a direct sum.* For the split rows
$`0 \to M \to M \times M' \to M' \to 0` and $`0 \to N \to N \times N' \to N' \to 0` and
$`i_2 = f \times g`, the connecting map vanishes. Let {lean}`β` be the exterior product of kernel
vectors $`(u_i, 0)` followed by $`(0, w_j)`, and {lean}`ε` that of the classes of $`(yf_i, 0)`
followed by $`(0, yg_j)` in the cokernel of {lean}`f.prodMap g`. If {lean}`ψ` and {lean}`χ` take the
value $`1` at the exterior products of the classes of {lean}`yf` in $`\operatorname{coker}(f)` and
of {lean}`yg` in $`\operatorname{coker}(g)`, then $`\beta \otimes \varphi` goes to
$`\varphi \varepsilon \cdot ((\alpha \otimes \psi) \otimes (\gamma \otimes \chi))`, where $`\alpha`
and $`\gamma` are the exterior products of {lean}`u` and {lean}`w`. -/
private theorem detLineEquivOfExact_prodMap_tmul (u : Fin (finrank K (ker f)) → ker f)
    (w : Fin (finrank K (ker g)) → ker g) {β : TauCeti.detLine K (ker (f.prodMap g))}
    (hβ : (β : ExteriorAlgebra K (ker (f.prodMap g))) = ExteriorAlgebra.ιMulti K _
      (Fin.append (fun i ↦ ⟨(u i, 0), by simp⟩) fun j ↦ ⟨(0, w j), by simp⟩))
    (yf : Fin (finrank K (N ⧸ range f)) → N) (yg : Fin (finrank K (N' ⧸ range g)) → N')
    {ε : TauCeti.detLine K ((N × N') ⧸ range (f.prodMap g))}
    (hε : (ε : ExteriorAlgebra K ((N × N') ⧸ range (f.prodMap g))) = ExteriorAlgebra.ιMulti K _
      (Fin.append (fun i ↦ (range (f.prodMap g)).mkQ (yf i, 0))
        fun j ↦ (range (f.prodMap g)).mkQ (0, yg j)))
    (φ : Dual K (TauCeti.detLine K ((N × N') ⧸ range (f.prodMap g))))
    {ψ : Dual K (TauCeti.detLine K (N ⧸ range f))}
    (hψ : ψ (exteriorPower.ιMulti K _ ((range f).mkQ ∘ yf)) = 1)
    {χ : Dual K (TauCeti.detLine K (N' ⧸ range g))}
    (hχ : χ (exteriorPower.ιMulti K _ ((range g).mkQ ∘ yg)) = 1) :
    detLineEquivOfExact Exact.inl_snd Exact.inl_snd (inl_injective (R := K))
        (snd_surjective (R := K)) (inl_injective (R := K)) (snd_surjective (R := K))
        (prodMap_comp_inl f g).symm (snd_comp_prodMap f g) (β ⊗ₜ φ) =
      φ ε • ((exteriorPower.ιMulti K _ u ⊗ₜ ψ) ⊗ₜ (exteriorPower.ιMulti K _ w ⊗ₜ χ)) := by
  have h₁ := (prodMap_comp_inl f g).symm
  have h₂ := snd_comp_prodMap f g
  have hf := Exact.inl_snd (R := K) (M := M) (N := M')
  have hg := Exact.inl_snd (R := K) (M := N) (N := N')
  -- The maps of the snake sequence `ker f → ker (f.prodMap g) → ker g → coker f → ⋯`.
  set F₂ := (snd K M M').restrict fun _ ↦ map_mem_ker_of_comp_eq (snd K M M') h₂
  set δ := hf.snakeδ hg snd_surjective inl_injective h₁ h₂
  set F₄ := (range f).mapQ (range (f.prodMap g)) (inl K N N') (range_le_comap_range_of_comp_eq h₁)
  set F₅ := (range (f.prodMap g)).mapQ (range g) (snd K N N')
    (range_le_comap_range_of_comp_eq h₂)
  -- The connecting map vanishes, so the snake sequence splits into kernels and cokernels.
  have hδ : δ = 0 := snakeδ_prodMap_eq_zero f g
  have hv : finrank K (range F₂) = finrank K (ker g) := by
    rw [range_eq_top.2 fun z ↦ ⟨⟨(0, z), by simp⟩, rfl⟩, finrank_top]
  have hw : finrank K (range δ) = 0 := by rw [hδ, range_zero, finrank_bot]
  have hx : finrank K (range F₄) = finrank K (N ⧸ range f) := finrank_range_of_inj <| by
    have h : Exact δ F₄ := hf.snakeδ_mapQ_range hg snd_surjective inl_injective h₁ h₂
    rwa [hδ, exact_zero_iff_injective] at h
  -- The data of `LinearMap.detLineEquivOfExact_tmul`: `(0, wⱼ)` lifts `w`, the connecting map
  -- contributes no vectors, and the classes of `(yfᵢ, 0)` and `(0, ygⱼ)` lift `yf` and `yg`.
  let F₁ := (inl K M M').restrict fun _ ↦ map_mem_ker_of_comp_eq (inl K M M') h₁
  let v : Fin (finrank K (range F₂)) → ker (f.prodMap g) :=
    (fun j ↦ ⟨(0, w j), by simp⟩) ∘ Fin.cast hv
  let x : Fin (finrank K (range F₄)) → N ⧸ range f := ((range f).mkQ ∘ yf) ∘ Fin.cast hx
  let y : Fin (finrank K (N' ⧸ range g)) → (N × N') ⧸ range (f.prodMap g) :=
    fun j ↦ (range (f.prodMap g)).mkQ (0, yg j)
  have hβ' : (β : ExteriorAlgebra K (ker (f.prodMap g))) =
      ExteriorAlgebra.ιMulti K _ (Fin.append (F₁ ∘ u) v) := by
    rw [show F₁ ∘ u = fun i ↦ ⟨(u i, 0), by simp⟩ from funext fun i ↦ by ext <;> simp [F₁],
      Fin.append_cast_right, TauCeti.ExteriorAlgebra.ιMulti_comp_cast, hβ]
  have hγ' : ((exteriorPower.ιMulti K _ w : TauCeti.detLine K (ker g)) :
      ExteriorAlgebra K (ker g)) =
      ExteriorAlgebra.ιMulti K _ (Fin.append (F₂ ∘ v) (fun _ : Fin (finrank K (range δ)) ↦ 0)) := by
    rw [exteriorPower.ιMulti_apply_coe, Fin.append_right_nil _ _ hw,
      TauCeti.ExteriorAlgebra.ιMulti_comp_cast]
    exact (TauCeti.ExteriorAlgebra.ιMulti_comp_cast hv w).symm
  have hδ' : ((exteriorPower.ιMulti K _ ((range f).mkQ ∘ yf) : TauCeti.detLine K (N ⧸ range f)) :
      ExteriorAlgebra K (N ⧸ range f)) =
      ExteriorAlgebra.ιMulti K _ (Fin.append (δ ∘ fun _ : Fin (finrank K (range δ)) ↦ 0) x) := by
    rw [exteriorPower.ιMulti_apply_coe, Fin.append_left_nil _ _ hw,
      TauCeti.ExteriorAlgebra.ιMulti_comp_cast, TauCeti.ExteriorAlgebra.ιMulti_comp_cast]
  have hε' : (ε : ExteriorAlgebra K ((N × N') ⧸ range (f.prodMap g))) =
      ExteriorAlgebra.ιMulti K _ (Fin.append (F₄ ∘ x) y) := by
    rw [show F₄ ∘ x = (fun i ↦ (range (f.prodMap g)).mkQ (yf i, 0)) ∘ Fin.cast hx from
      funext fun i ↦ by simp [x, F₄], Fin.append_cast_left,
      TauCeti.ExteriorAlgebra.ιMulti_comp_cast, hε]
  have hχ' : χ (exteriorPower.ιMulti K _ (F₅ ∘ y)) = 1 := by
    rwa [show F₅ ∘ y = (range g).mkQ ∘ yg from funext fun j ↦ by simp [F₅, y]]
  exact detLineEquivOfExact_tmul hf hg inl_injective snd_surjective inl_injective snd_surjective
    h₁ h₂ u v (fun _ ↦ 0) x y hβ' hγ' hδ' hε' φ hψ hχ'

/-- {forward}`LinearMap.detLineEquivOfExact_prodMap` on $`\beta \otimes \varphi`, for {lean}`β` the
exterior product of kernel vectors $`(u_i, 0)` followed by $`(0, w_j)` of {lean}`f.prodMap g`. -/
private theorem detLineEquivOfExact_prodMap_tmul_eq_smul (u : Fin (finrank K (ker f)) → ker f)
    (w : Fin (finrank K (ker g)) → ker g) {β : TauCeti.detLine K (ker (f.prodMap g))}
    (hβ : (β : ExteriorAlgebra K (ker (f.prodMap g))) = ExteriorAlgebra.ιMulti K _
      (Fin.append (fun i ↦ ⟨(u i, 0), by simp⟩) fun j ↦ ⟨(0, w j), by simp⟩))
    (φ : Dual K (TauCeti.detLine K ((N × N') ⧸ range (f.prodMap g)))) :
    detLineEquivOfExact Exact.inl_snd Exact.inl_snd (inl_injective (R := K))
        (snd_surjective (R := K)) (inl_injective (R := K)) (snd_surjective (R := K))
        (prodMap_comp_inl f g).symm (snd_comp_prodMap f g) (β ⊗ₜ φ) =
      (-1 : K) ^ (finrank K (N ⧸ range f) * finrank K (ker g)) •
        detLineProdMapEquiv f g (β ⊗ₜ φ) := by
  -- Lifts of bases of `coker f` and `coker g`, and functionals normalized on their products.
  have hcf := (exteriorPower.ιMulti_ne_zero_iff _).2
    (Module.finBasis K (N ⧸ range f)).linearIndependent
  have hcg := (exteriorPower.ιMulti_ne_zero_iff _).2
    (Module.finBasis K (N' ⧸ range g)).linearIndependent
  choose yf hyf using fun i ↦ (range f).mkQ_surjective (Module.finBasis K (N ⧸ range f) i)
  choose yg hyg using fun j ↦ (range g).mkQ_surjective (Module.finBasis K (N' ⧸ range g) j)
  rw [← show (range f).mkQ ∘ yf = _ from funext hyf] at hcf
  rw [← show (range g).mkQ ∘ yg = _ from funext hyg] at hcg
  choose ψ hψ using Module.Projective.exists_dual_eq_one K hcf
  choose χ hχ using Module.Projective.exists_dual_eq_one K hcg
  -- The exterior product of the classes of `(yfᵢ, 0)` and `(0, ygⱼ)`.
  have hc : finrank K ((N × N') ⧸ range (f.prodMap g)) =
      finrank K (N ⧸ range f) + finrank K (N' ⧸ range g) := by
    rw [((Submodule.quotEquivOfEq _ _ (range_prodMap f g)).trans
      (Submodule.quotientProdEquiv _ _)).finrank_eq, Module.finrank_prod]
  choose ε hε using (show ∃ ε : TauCeti.detLine K ((N × N') ⧸ range (f.prodMap g)),
      (ε : ExteriorAlgebra K ((N × N') ⧸ range (f.prodMap g))) = ExteriorAlgebra.ιMulti K _
        (Fin.append (fun i ↦ (range (f.prodMap g)).mkQ (yf i, 0))
          fun j ↦ (range (f.prodMap g)).mkQ (0, yg j)) from
    ⟨exteriorPower.ιMulti K _ (Fin.append _ _ ∘ Fin.cast hc), by
      rw [exteriorPower.ιMulti_apply_coe, TauCeti.ExteriorAlgebra.ιMulti_comp_cast]⟩)
  have hL := detLineEquivOfExact_prodMap_tmul f g u w hβ yf yg hε φ hψ hχ
  have hR := detLineProdMapEquiv_tmul f g u w yf yg hβ hε φ
  have hsign (a : K) (t : TauCeti.detLine K (ker f) ⊗[K] TauCeti.detLine K (ker g)) :
      a • t = (-1 : K) ^ (finrank K (N ⧸ range f) * finrank K (ker g)) •
        (((-1) ^ (finrank K (N ⧸ range f) * finrank K (ker g)) * a) • t) := by
    rw [smul_smul, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
  -- Pairing with the classes of `yf` and `yg` is injective; both sides pair to `φ ε • (α ⊗ γ)`.
  let E := TensorProduct.map
    ((TensorProduct.rid K (TauCeti.detLine K (ker f))).toLinearMap ∘ₗ
      (Dual.eval K _ (exteriorPower.ιMulti K _ ((range f).mkQ ∘ yf))).lTensor _)
    ((TensorProduct.rid K (TauCeti.detLine K (ker g))).toLinearMap ∘ₗ
      (Dual.eval K _ (exteriorPower.ιMulti K _ ((range g).mkQ ∘ yg))).lTensor _)
  refine TensorProduct.map_injective_of_flat_flat _ _
    (TauCeti.rid_lTensor_eval_injective (TauCeti.finrank_detLine K _) hcf)
    (TauCeti.rid_lTensor_eval_injective (TauCeti.finrank_detLine K _) hcg) (?_ : E _ = E _)
  calc E _ = E (φ ε • ((exteriorPower.ιMulti K _ u ⊗ₜ ψ) ⊗ₜ
        (exteriorPower.ιMulti K _ w ⊗ₜ χ))) := congrArg E hL
    _ = φ ε • (exteriorPower.ιMulti K _ u ⊗ₜ exteriorPower.ιMulti K _ w) := by
      simp only [E, LinearMap.map_smul, TensorProduct.map_tmul, LinearMap.comp_apply,
        LinearMap.lTensor_tmul, Dual.eval_apply, hψ, hχ, LinearEquiv.coe_toLinearMap,
        TensorProduct.rid_tmul, one_smul]
    _ = (-1 : K) ^ (finrank K (N ⧸ range f) * finrank K (ker g)) •
        (((-1) ^ (finrank K (N ⧸ range f) * finrank K (ker g)) * φ ε) •
          (exteriorPower.ιMulti K _ u ⊗ₜ exteriorPower.ιMulti K _ w)) := hsign _ _
    _ = (-1 : K) ^ (finrank K (N ⧸ range f) * finrank K (ker g)) •
        E (detLineProdMapEquiv f g (β ⊗ₜ φ)) := congrArg _ hR.symm
    _ = E _ := (LinearMap.map_smul E _ _).symm

omit [FiniteDimensional K (N ⧸ range f)] [FiniteDimensional K (N' ⧸ range g)] in
/-- The exterior product of a basis of {lean}`ker f`, placed in $`\ker f \times 0`, followed by a
basis of {lean}`ker g`, placed in $`0 \times \ker g`, is a nonzero element of the line
$`\det(\ker(f \times g))`. -/
private theorem exists_ιMulti_append_ne_zero :
    ∃ β : TauCeti.detLine K (ker (f.prodMap g)),
      (β : ExteriorAlgebra K (ker (f.prodMap g))) = ExteriorAlgebra.ιMulti K _
        (Fin.append (fun i ↦ ⟨(Module.finBasis K (ker f) i, 0), by simp⟩)
          fun j ↦ ⟨(0, Module.finBasis K (ker g) j), by simp⟩) ∧ β ≠ 0 := by
  have hv : LinearIndependent K (Fin.append
      (fun i ↦ (⟨(Module.finBasis K (ker f) i, 0), by simp⟩ : ker (f.prodMap g)))
      fun j ↦ ⟨(0, Module.finBasis K (ker g) j), by simp⟩) := by
    refine LinearIndependent.of_comp (ker (f.prodMap g)).subtype ?_
    convert (linearIndependent_inl_union_inr'
      ((Module.finBasis K (ker f)).linearIndependent.map' (ker f).subtype
        (Submodule.ker_subtype _))
      ((Module.finBasis K (ker g)).linearIndependent.map' (ker g).subtype
        (Submodule.ker_subtype _))).comp _ finSumFinEquiv.symm.injective using 1
    funext i
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) i <;> simp
  have hk : finrank K (ker (f.prodMap g)) = finrank K (ker f) + finrank K (ker g) := by
    rw [((LinearEquiv.ofEq _ _ (ker_prodMap f g)).trans (Submodule.prodEquiv _ _)).finrank_eq,
      Module.finrank_prod]
  exact ⟨exteriorPower.ιMulti K _ (Fin.append _ _ ∘ Fin.cast hk), by
    rw [exteriorPower.ιMulti_apply_coe, TauCeti.ExteriorAlgebra.ιMulti_comp_cast],
    (exteriorPower.ιMulti_ne_zero_iff _).2 (hv.comp _ (Fin.cast_injective hk))⟩

/-- *The determinant line of a split sequence.* For the split rows
$`0 \to M \to M \times M' \to M' \to 0` and $`0 \to N \to N \times N' \to N' \to 0` and the vertical
maps {lean}`f`, {lean}`f.prodMap g` and {lean}`g`, the isomorphism
{name}`LinearMap.detLineEquivOfExact` is the direct-sum isomorphism
{name}`LinearMap.detLineProdMapEquiv` up to the sign
$`(-1)^{\dim(\operatorname{coker}(f)) \cdot \dim(\ker g)}`. Here the connecting map vanishes, and
the snake sequence keeps $`(\det(\operatorname{coker}(f)))^*` after $`\det(\ker g)`, where
{name}`LinearMap.detLineProdMapEquiv` pays the Koszul sign of moving it past. -/
theorem detLineEquivOfExact_prodMap :
    (detLineEquivOfExact Exact.inl_snd Exact.inl_snd (inl_injective (R := K))
        (snd_surjective (R := K)) (inl_injective (R := K)) (snd_surjective (R := K))
        (prodMap_comp_inl f g).symm (snd_comp_prodMap f g) :
        (f.prodMap g).detLine →ₗ[K] f.detLine ⊗[K] g.detLine) =
      (-1 : K) ^ (finrank K (N ⧸ range f) * finrank K (ker g)) •
        (detLineProdMapEquiv f g : (f.prodMap g).detLine →ₗ[K] f.detLine ⊗[K] g.detLine) := by
  -- Both sides are linear, and agree on `β ⊗ φ` for the spanning element `β` of
  -- `det (ker (f.prodMap g))`.
  obtain ⟨β, hβ, hβ₀⟩ := exists_ιMulti_append_ne_zero f g
  refine TensorProduct.ext' fun b φ ↦ ?_
  obtain ⟨r, rfl⟩ := (finrank_eq_one_iff_of_ne_zero' (V := TauCeti.detLine K (ker (f.prodMap g)))
    _ hβ₀).1 (TauCeti.finrank_detLine K (ker (f.prodMap g))) b
  have h := detLineEquivOfExact_prodMap_tmul_eq_smul f g _ _ hβ φ
  simp only [LinearMap.smul_apply, LinearEquiv.coe_toLinearMap, ← smul_tmul', LinearEquiv.map_smul,
      h]
  exact smul_comm _ _ _

end Prod

end LinearMap
