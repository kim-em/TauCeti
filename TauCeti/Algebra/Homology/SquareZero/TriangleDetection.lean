/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.SquareZero
import Mathlib.Tactic.Abel
import scripts.DocRoles

set_option doc.verso true

/-!
# The exact triangle detection lemma

Let $`(M_0, d_0) \to (M_1, d_1) \to (M_2, d_2) \to \cdots` be a sequence of differential modules and
chain maps $`f_i : M_i \to M_{i+1}` in which each composite $`f_{i+1} \circ f_i` is null-homotopic,
by a homotopy $`h_i : M_i \to M_{i+2}` with
$`f_{i+1} \circ f_i = d_{i+2} \circ h_i + h_i \circ d_i`. The maps

$`\psi_i = f_{i+2} \circ h_i - h_{i+1} \circ f_i : M_i \to M_{i+3}`

then satisfy $`d_{i+3} \circ \psi_i = -\psi_i \circ d_i`, so they send cycles to cycles and
boundaries to boundaries. The *exact triangle detection lemma* of Ozsváth and Szabó says that if the
$`\psi_i` induce isomorphisms on homology, then the homology of the cone of $`f_i` is the homology
of $`M_{i+2}`, and the sequence of homologies is exact. When the sequence is periodic of period
three, $`M_{i+3} = M_i`, this is an exact triangle

$`H(M_0) \to H(M_1) \to H(M_2) \to H(M_0)`.

This is how the surgery exact triangles of Heegaard Floer homology are proved: the maps $`f_i` count
holomorphic triangles, the homotopies $`h_i` count holomorphic quadrilaterals, and the $`\psi_i` are
shown to be quasi-isomorphisms by an area filtration argument.

Only a few of the hypotheses are needed for each conclusion, and they are stated elementwise, in the
form of {name}`LinearMap.homologyMap_surjective_iff` and
{name}`LinearMap.homologyMap_injective_iff`: $`\psi_i` is surjective on homology when every cycle of
$`d_{i+3}` differs from the image of a cycle of $`d_i` by a boundary, and injective on homology when
a cycle of $`d_i` whose image is a boundary is a boundary. Since $`\psi_i` anticommutes with the
differentials rather than commuting with them, it is not a chain map in the sense of
{name}`LinearMap.homologyMap`, which is why these hypotheses are not phrased through induced maps.

* *Exactness.* The composite $`f_1 \circ f_0` is zero on homology. If $`\psi_0` is surjective and
  $`\psi_1` is injective on homology, a cycle $`b` of $`d_1` with $`f_1 b` a boundary is homologous
  to the image of a cycle of $`d_0` ({forward}`LinearMap.exists_mem_ker_sub_mem_range_of_triangle`).
  Indeed, if $`f_1 b = d_2 c`, then $`h_1 b - f_2 c` is a cycle, homologous to $`\psi_0 a` for a
  cycle $`a`, and applying $`f_3` shows that $`\psi_1(b + f_0(a))` is a boundary. So the induced
  maps on homology are exact at $`H(M_1)` ({forward}`LinearMap.exact_homologyMap_of_triangle`).
* *The cone.* The map $`\alpha (a, b) = h_0 a + f_1 b` from the mapping cone
  $`(a, b) \mapsto (-d_0 a, f_0 a + d_1 b)` of $`f_0` to $`M_2` is a chain map
  ({name}`LinearMap.coprod_comp_mappingCone`). If $`\psi_0` and $`\psi_1` induce isomorphisms on
  homology and $`\psi_2` is injective on homology, it induces an isomorphism on homology
  ({forward}`LinearMap.homologyMap_coprod_bijective_of_triangle`).
* *Exact triangles.* For three differential modules with chain maps $`f_0 : M_0 \to M_1`,
  $`f_1 : M_1 \to M_2`, $`f_2 : M_2 \to M_0` and homotopies $`h_0 : M_0 \to M_2`,
  $`h_1 : M_1 \to M_0`, $`h_2 : M_2 \to M_1`, if the three maps $`\psi_i : M_i \to M_i` induce
  isomorphisms on homology, the homologies form an exact triangle
  ({forward}`LinearMap.exact_homologyMap_of_cyclic_triangle`).

Nothing here needs the coefficients to have characteristic two, and the modules carry no grading.
Over $`\mathbb{F}_2` the signs disappear, and $`\psi_i = f_{i+2} \circ h_i + h_{i+1} \circ f_i` is
the map of Ozsváth and Szabó.

## Main results

* {forward}`LinearMap.exists_mem_ker_sub_mem_range_of_triangle`: exactness at $`M_1`, elementwise.
* {forward}`LinearMap.exact_homologyMap_of_triangle`: the induced maps on homology are exact at
  $`H(M_1)`.
* {forward}`LinearMap.homologyMap_coprod_bijective_of_triangle`: the chain map
  $`(a, b) \mapsto h_0 a + f_1 b` from the cone of $`f_0` to $`M_2` induces an isomorphism on
  homology.
* {forward}`LinearMap.exact_homologyMap_of_cyclic_triangle`: the exact triangle of homologies.

## References

* P. Ozsváth and Z. Szabó, _On the Heegaard Floer homology of branched double-covers_, Adv. Math.
  *194* (2005), 1--33, [arXiv:math/0309170](https://arxiv.org/abs/math/0309170), Lemma 4.2.
* P. Ozsváth and Z. Szabó, *Holomorphic disks and three-manifold invariants: properties and
  applications*, Ann. of Math. *159* (2004), 1159--1245, Section 9 (the surgery exact triangle).
-/

public section

namespace LinearMap

section Sequence

variable {S M₀ M₁ M₂ M₃ M₄ M₅ : Type*} [Ring S]
  [AddCommGroup M₀] [Module S M₀] [AddCommGroup M₁] [Module S M₁]
  [AddCommGroup M₂] [Module S M₂] [AddCommGroup M₃] [Module S M₃]
  [AddCommGroup M₄] [Module S M₄] [AddCommGroup M₅] [Module S M₅]
  {d₀ : M₀ →ₗ[S] M₀} {d₁ : M₁ →ₗ[S] M₁} {d₂ : M₂ →ₗ[S] M₂} {d₃ : M₃ →ₗ[S] M₃}
  {d₄ : M₄ →ₗ[S] M₄} {d₅ : M₅ →ₗ[S] M₅}
  {f₀ : M₀ →ₗ[S] M₁} {f₁ : M₁ →ₗ[S] M₂} {f₂ : M₂ →ₗ[S] M₃} {f₃ : M₃ →ₗ[S] M₄}
  {f₄ : M₄ →ₗ[S] M₅}
  {h₀ : M₀ →ₗ[S] M₂} {h₁ : M₁ →ₗ[S] M₃} {h₂ : M₂ →ₗ[S] M₄} {h₃ : M₃ →ₗ[S] M₅}

/-- *Exactness in the triangle detection lemma*, elementwise. Let $`f_0, \ldots, f_3` be chain maps
with null-homotopic composites, $`f_{i+1} \circ f_i = d_{i+2} \circ h_i + h_i \circ d_i`. Suppose
that $`\psi_0 = f_2 \circ h_0 - h_1 \circ f_0` is surjective on homology, in the sense that every
cycle of {lean}`d₃` differs from $`\psi_0` of a cycle of {lean}`d₀` by a boundary, and that
$`\psi_1 = f_3 \circ h_1 - h_2 \circ f_1` is injective on homology, in the sense that a cycle of
{lean}`d₁` whose image under $`\psi_1` is a boundary is a boundary. Then every cycle {lean}`b` of
{lean}`d₁` such that {lean}`f₁ b` is a boundary differs from the image under {lean}`f₀` of a cycle
of {lean}`d₀` by a boundary. -/
theorem exists_mem_ker_sub_mem_range_of_triangle
    (hf₀ : f₀ ∘ₗ d₀ = d₁ ∘ₗ f₀) (hf₂ : f₂ ∘ₗ d₂ = d₃ ∘ₗ f₂) (hf₃ : f₃ ∘ₗ d₃ = d₄ ∘ₗ f₃)
    (hh₀ : f₁ ∘ₗ f₀ = d₂ ∘ₗ h₀ + h₀ ∘ₗ d₀) (hh₁ : f₂ ∘ₗ f₁ = d₃ ∘ₗ h₁ + h₁ ∘ₗ d₁)
    (hh₂ : f₃ ∘ₗ f₂ = d₄ ∘ₗ h₂ + h₂ ∘ₗ d₂)
    (hψ₀ : ∀ n ∈ ker d₃, ∃ m ∈ ker d₀, n - (f₂ ∘ₗ h₀ - h₁ ∘ₗ f₀) m ∈ range d₃)
    (hψ₁' : ∀ m ∈ ker d₁, (f₃ ∘ₗ h₁ - h₂ ∘ₗ f₁) m ∈ range d₄ → m ∈ range d₁)
    {b : M₁} (hb : b ∈ ker d₁) (hfb : f₁ b ∈ range d₂) :
    ∃ a ∈ ker d₀, b - f₀ a ∈ range d₁ := by
  simp only [LinearMap.ext_iff, comp_apply, LinearMap.add_apply] at hf₀ hf₂ hf₃ hh₀ hh₁ hh₂
  rw [mem_ker] at hb
  obtain ⟨c, hc⟩ := hfb
  -- `h₁ b - f₂ c` is a cycle, homologous to `ψ₀ a` for a cycle `a`.
  obtain ⟨a, ha, e, he⟩ := hψ₀ (h₁ b - f₂ c) (by simp [← hf₂, hc, hh₁, hb])
  rw [mem_ker] at ha
  have hd₂h₀ : d₂ (h₀ a) = f₁ (f₀ a) := by simp [hh₀, ha]
  -- Applying `f₃` shows that `ψ₁ (b + f₀ a)` is a boundary.
  have hb' : b + f₀ a ∈ range d₁ := by
    refine hψ₁' _ (by simp [hb, ← hf₀, ha]) ⟨f₃ e + h₂ c + h₂ (h₀ a), ?_⟩
    have he' := congr(f₃ $he)
    simp only [hf₃, map_sub, LinearMap.sub_apply, comp_apply, hh₂, hc, hd₂h₀] at he'
    simp only [map_add, he', LinearMap.sub_apply, comp_apply]
    abel
  exact ⟨-a, by simpa using ha, by simpa [sub_eq_add_neg] using hb'⟩

/-- *Exactness in the triangle detection lemma.* Let $`f_0, \ldots, f_3` be chain maps with
null-homotopic composites, $`f_{i+1} \circ f_i = d_{i+2} \circ h_i + h_i \circ d_i`. If
$`\psi_0 = f_2 \circ h_0 - h_1 \circ f_0` is surjective on homology and
$`\psi_1 = f_3 \circ h_1 - h_2 \circ f_1` is injective on homology, both stated elementwise, then
the maps induced by {lean}`f₀` and {lean}`f₁` on homology are exact at $`H(M_1)`. -/
theorem exact_homologyMap_of_triangle (hd₀ : d₀ ∘ₗ d₀ = 0) (hd₁ : d₁ ∘ₗ d₁ = 0)
    (hd₂ : d₂ ∘ₗ d₂ = 0) (hf₀ : f₀ ∘ₗ d₀ = d₁ ∘ₗ f₀) (hf₁ : f₁ ∘ₗ d₁ = d₂ ∘ₗ f₁)
    (hf₂ : f₂ ∘ₗ d₂ = d₃ ∘ₗ f₂) (hf₃ : f₃ ∘ₗ d₃ = d₄ ∘ₗ f₃)
    (hh₀ : f₁ ∘ₗ f₀ = d₂ ∘ₗ h₀ + h₀ ∘ₗ d₀) (hh₁ : f₂ ∘ₗ f₁ = d₃ ∘ₗ h₁ + h₁ ∘ₗ d₁)
    (hh₂ : f₃ ∘ₗ f₂ = d₄ ∘ₗ h₂ + h₂ ∘ₗ d₂)
    (hψ₀ : ∀ n ∈ ker d₃, ∃ m ∈ ker d₀, n - (f₂ ∘ₗ h₀ - h₁ ∘ₗ f₀) m ∈ range d₃)
    (hψ₁' : ∀ m ∈ ker d₁, (f₃ ∘ₗ h₁ - h₂ ∘ₗ f₁) m ∈ range d₄ → m ∈ range d₁) :
    Function.Exact (homologyMap f₀ hd₀ hd₁ hf₀) (homologyMap f₁ hd₁ hd₂ hf₁) := by
  intro y
  constructor
  · intro hy
    obtain ⟨b, rfl⟩ := d₁.homologyπ_surjective hd₁ y
    rw [homologyπ_apply, homologyMap_mk, Submodule.Quotient.mk_eq_zero, mem_boundariesInKer] at hy
    obtain ⟨a, ha, hab⟩ := exists_mem_ker_sub_mem_range_of_triangle hf₀ hf₂ hf₃ hh₀ hh₁ hh₂ hψ₀
      hψ₁' b.property hy
    refine ⟨d₀.homologyπ hd₀ ⟨a, ha⟩, ?_⟩
    simpa [homologyπ_apply, Submodule.Quotient.eq, mem_boundariesInKer] using neg_mem hab
  · rintro ⟨x, rfl⟩
    rw [homologyMap_homologyMap,
      homologyMap_eq_of_sub_eq (f₁ ∘ₗ f₀) 0 h₀ hd₀ hd₂ _ (by simp) (by simpa using hh₀),
      homologyMap_zero, LinearMap.zero_apply]

/-- The injectivity half of {forward}`LinearMap.homologyMap_coprod_bijective_of_triangle`: a cycle
of the mapping cone of {lean}`f₀` whose image $`h_0 a + f_1 b` is a boundary is a boundary. -/
private theorem mem_range_mappingCone_of_triangle
    (hf₀ : f₀ ∘ₗ d₀ = d₁ ∘ₗ f₀) (hf₂ : f₂ ∘ₗ d₂ = d₃ ∘ₗ f₂) (hf₃ : f₃ ∘ₗ d₃ = d₄ ∘ₗ f₃)
    (hh₀ : f₁ ∘ₗ f₀ = d₂ ∘ₗ h₀ + h₀ ∘ₗ d₀) (hh₁ : f₂ ∘ₗ f₁ = d₃ ∘ₗ h₁ + h₁ ∘ₗ d₁)
    (hh₂ : f₃ ∘ₗ f₂ = d₄ ∘ₗ h₂ + h₂ ∘ₗ d₂)
    (hψ₀ : ∀ n ∈ ker d₃, ∃ m ∈ ker d₀, n - (f₂ ∘ₗ h₀ - h₁ ∘ₗ f₀) m ∈ range d₃)
    (hψ₀' : ∀ m ∈ ker d₀, (f₂ ∘ₗ h₀ - h₁ ∘ₗ f₀) m ∈ range d₃ → m ∈ range d₀)
    (hψ₁' : ∀ m ∈ ker d₁, (f₃ ∘ₗ h₁ - h₂ ∘ₗ f₁) m ∈ range d₄ → m ∈ range d₁)
    (x : M₀ × M₁) (hx : x ∈ ker (mappingCone d₀ d₁ f₀)) (hαx : h₀.coprod f₁ x ∈ range d₂) :
    x ∈ range (mappingCone d₀ d₁ f₀) := by
  have key {b : M₁} :=
    exists_mem_ker_sub_mem_range_of_triangle (b := b) hf₀ hf₂ hf₃ hh₀ hh₁ hh₂ hψ₀ hψ₁'
  simp only [LinearMap.ext_iff, comp_apply, LinearMap.add_apply] at hf₀ hf₂ hh₀ hh₁
  obtain ⟨a, b⟩ := x
  obtain ⟨c, hc⟩ := hαx
  simp only [mem_ker, mappingCone_apply, Prod.mk_eq_zero, neg_eq_zero] at hx
  obtain ⟨ha, hab⟩ := hx
  simp only [coprod_apply] at hc
  -- `ψ₀ a` is the boundary of `f₂ c - h₁ b`, so `a = d₀ x`.
  obtain ⟨x, rfl⟩ := hψ₀' a (mem_ker.mpr ha) ⟨f₂ c - h₁ b, by
    have hb : d₁ b = -f₀ a := eq_neg_of_add_eq_zero_right hab
    simp only [map_sub, ← hf₂, hc, map_add, hh₁, hb, map_neg, LinearMap.sub_apply, comp_apply]
    abel⟩
  -- Then `b + f₀ x` is a cycle whose image under `f₁` is a boundary, so it comes from `M₀`.
  have hbx : b + f₀ x ∈ ker d₁ := by
    rw [mem_ker, map_add, ← hf₀]
    exact (add_comm _ _).trans hab
  obtain ⟨a', ha', y, hy⟩ := key hbx ⟨c + h₀ x, by
    simp only [map_add, hc, hh₀]
    abel⟩
  refine ⟨(a' - x, y), ?_⟩
  simp only [mappingCone_apply, map_sub, mem_ker.mp ha', zero_sub, neg_neg, Prod.mk.injEq,
    true_and, hy]
  abel

/-- The surjectivity half of {forward}`LinearMap.homologyMap_coprod_bijective_of_triangle`: every
cycle of {lean}`d₂` differs from the image $`h_0 a + f_1 b` of a cycle of the mapping cone of
{lean}`f₀` by a boundary. -/
private theorem exists_mem_ker_mappingCone_sub_mem_range_of_triangle
    (hf₀ : f₀ ∘ₗ d₀ = d₁ ∘ₗ f₀) (hf₁ : f₁ ∘ₗ d₁ = d₂ ∘ₗ f₁)
    (hf₂ : f₂ ∘ₗ d₂ = d₃ ∘ₗ f₂) (hf₃ : f₃ ∘ₗ d₃ = d₄ ∘ₗ f₃) (hf₄ : f₄ ∘ₗ d₄ = d₅ ∘ₗ f₄)
    (hh₀ : f₁ ∘ₗ f₀ = d₂ ∘ₗ h₀ + h₀ ∘ₗ d₀) (hh₁ : f₂ ∘ₗ f₁ = d₃ ∘ₗ h₁ + h₁ ∘ₗ d₁)
    (hh₂ : f₃ ∘ₗ f₂ = d₄ ∘ₗ h₂ + h₂ ∘ₗ d₂) (hh₃ : f₄ ∘ₗ f₃ = d₅ ∘ₗ h₃ + h₃ ∘ₗ d₃)
    (hψ₀ : ∀ n ∈ ker d₃, ∃ m ∈ ker d₀, n - (f₂ ∘ₗ h₀ - h₁ ∘ₗ f₀) m ∈ range d₃)
    (hψ₁ : ∀ n ∈ ker d₄, ∃ m ∈ ker d₁, n - (f₃ ∘ₗ h₁ - h₂ ∘ₗ f₁) m ∈ range d₄)
    (hψ₁' : ∀ m ∈ ker d₁, (f₃ ∘ₗ h₁ - h₂ ∘ₗ f₁) m ∈ range d₄ → m ∈ range d₁)
    (hψ₂' : ∀ m ∈ ker d₂, (f₄ ∘ₗ h₂ - h₃ ∘ₗ f₂) m ∈ range d₅ → m ∈ range d₂)
    (c : M₂) (hc : c ∈ ker d₂) :
    ∃ x ∈ ker (mappingCone d₀ d₁ f₀), c - h₀.coprod f₁ x ∈ range d₂ := by
  have key {c : M₂} :=
    exists_mem_ker_sub_mem_range_of_triangle (b := c) hf₁ hf₃ hf₄ hh₁ hh₂ hh₃ hψ₁ hψ₂'
  simp only [LinearMap.ext_iff, comp_apply, LinearMap.add_apply] at hf₀ hf₁ hf₂ hf₃ hh₀ hh₁ hh₂
  rw [mem_ker] at hc
  obtain ⟨a, ha, e, he⟩ := hψ₀ (f₂ c) (by simp [← hf₂, hc])
  rw [mem_ker] at ha
  simp only [LinearMap.sub_apply, comp_apply] at he
  have hd₂h₀ : d₂ (h₀ a) = f₁ (f₀ a) := by simp [hh₀, ha]
  -- `ψ₁ (f₀ a)` is a boundary, so `f₀ a = d₁ b` for some `b`.
  obtain ⟨b, hb⟩ := hψ₁' (f₀ a) (by simp [← hf₀, ha])
    ⟨h₂ (h₀ a) - h₂ c + f₃ e, by
      simp only [map_add, map_sub, ← hf₃, he, LinearMap.sub_apply, comp_apply, hh₂, hc, hd₂h₀,
        map_zero, add_zero]
      abel⟩
  -- `c - h₀ a + f₁ b` is a cycle killed by `f₂` in homology, so it comes from `M₁`.
  have hc' : c - (h₀ a + f₁ (-b)) ∈ ker d₂ := by
    simp only [mem_ker, map_sub, map_add, map_neg, hd₂h₀, ← hf₁, hb, hc]
    abel
  obtain ⟨b', hb', z, hz⟩ := key hc' ⟨e - h₁ (-b), by
    simp only [map_sub, map_add, map_neg, he, hh₁, hb]
    abel⟩
  refine ⟨(a, -b + b'), by simp [ha, hb, mem_ker.mp hb'], z, ?_⟩
  rw [hz, coprod_apply, map_add]
  abel

/-- *The triangle detection lemma.* Let $`f_0, \ldots, f_4` be chain maps with null-homotopic
composites, $`f_{i+1} \circ f_i = d_{i+2} \circ h_i + h_i \circ d_i`, and suppose that the maps
$`\psi_i = f_{i+2} \circ h_i - h_{i+1} \circ f_i` induce isomorphisms on homology for $`i = 0, 1`
and an injection for $`i = 2`, all stated elementwise. Then the chain map
$`(a, b) \mapsto h_0 a + f_1 b` from the mapping cone of {lean}`f₀` to {lean}`M₂` induces an
isomorphism on homology. -/
theorem homologyMap_coprod_bijective_of_triangle (hd₀ : d₀ ∘ₗ d₀ = 0) (hd₁ : d₁ ∘ₗ d₁ = 0)
    (hd₂ : d₂ ∘ₗ d₂ = 0) (hf₀ : f₀ ∘ₗ d₀ = d₁ ∘ₗ f₀) (hf₁ : f₁ ∘ₗ d₁ = d₂ ∘ₗ f₁)
    (hf₂ : f₂ ∘ₗ d₂ = d₃ ∘ₗ f₂) (hf₃ : f₃ ∘ₗ d₃ = d₄ ∘ₗ f₃) (hf₄ : f₄ ∘ₗ d₄ = d₅ ∘ₗ f₄)
    (hh₀ : f₁ ∘ₗ f₀ = d₂ ∘ₗ h₀ + h₀ ∘ₗ d₀) (hh₁ : f₂ ∘ₗ f₁ = d₃ ∘ₗ h₁ + h₁ ∘ₗ d₁)
    (hh₂ : f₃ ∘ₗ f₂ = d₄ ∘ₗ h₂ + h₂ ∘ₗ d₂) (hh₃ : f₄ ∘ₗ f₃ = d₅ ∘ₗ h₃ + h₃ ∘ₗ d₃)
    (hψ₀ : ∀ n ∈ ker d₃, ∃ m ∈ ker d₀, n - (f₂ ∘ₗ h₀ - h₁ ∘ₗ f₀) m ∈ range d₃)
    (hψ₀' : ∀ m ∈ ker d₀, (f₂ ∘ₗ h₀ - h₁ ∘ₗ f₀) m ∈ range d₃ → m ∈ range d₀)
    (hψ₁ : ∀ n ∈ ker d₄, ∃ m ∈ ker d₁, n - (f₃ ∘ₗ h₁ - h₂ ∘ₗ f₁) m ∈ range d₄)
    (hψ₁' : ∀ m ∈ ker d₁, (f₃ ∘ₗ h₁ - h₂ ∘ₗ f₁) m ∈ range d₄ → m ∈ range d₁)
    (hψ₂' : ∀ m ∈ ker d₂, (f₄ ∘ₗ h₂ - h₃ ∘ₗ f₂) m ∈ range d₅ → m ∈ range d₂) :
    Function.Bijective (homologyMap (h₀.coprod f₁) (mappingCone_comp_self f₀ hd₀ hd₁ hf₀) hd₂
      (coprod_comp_mappingCone hf₁ hh₀)) := by
  rw [Function.Bijective, homologyMap_injective_iff, homologyMap_surjective_iff]
  exact ⟨mem_range_mappingCone_of_triangle hf₀ hf₂ hf₃ hh₀ hh₁ hh₂ hψ₀ hψ₀' hψ₁',
    exists_mem_ker_mappingCone_sub_mem_range_of_triangle hf₀ hf₁ hf₂ hf₃ hf₄ hh₀ hh₁ hh₂ hh₃ hψ₀
      hψ₁ hψ₁' hψ₂'⟩

end Sequence

section Cyclic

variable {S M₀ M₁ M₂ : Type*} [Ring S]
  [AddCommGroup M₀] [Module S M₀] [AddCommGroup M₁] [Module S M₁]
  [AddCommGroup M₂] [Module S M₂]
  {d₀ : M₀ →ₗ[S] M₀} {d₁ : M₁ →ₗ[S] M₁} {d₂ : M₂ →ₗ[S] M₂}
  {f₀ : M₀ →ₗ[S] M₁} {f₁ : M₁ →ₗ[S] M₂} {f₂ : M₂ →ₗ[S] M₀}
  {h₀ : M₀ →ₗ[S] M₂} {h₁ : M₁ →ₗ[S] M₀} {h₂ : M₂ →ₗ[S] M₁}

/-- *The exact triangle detection lemma.* Let $`f_0 : M_0 \to M_1`, $`f_1 : M_1 \to M_2` and
$`f_2 : M_2 \to M_0` be chain maps whose consecutive composites are null-homotopic,
$`f_1 \circ f_0 = d_2 \circ h_0 + h_0 \circ d_0`, $`f_2 \circ f_1 = d_0 \circ h_1 + h_1 \circ d_1`
and $`f_0 \circ f_2 = d_1 \circ h_2 + h_2 \circ d_2`. If the three maps
$`\psi_0 = f_2 \circ h_0 - h_1 \circ f_0`, $`\psi_1 = f_0 \circ h_1 - h_2 \circ f_1` and
$`\psi_2 = f_1 \circ h_2 - h_0 \circ f_2` induce isomorphisms on homology, stated elementwise, then
the induced maps on homology form an exact triangle $`H(M_0) \to H(M_1) \to H(M_2) \to H(M_0)`. -/
theorem exact_homologyMap_of_cyclic_triangle (hd₀ : d₀ ∘ₗ d₀ = 0) (hd₁ : d₁ ∘ₗ d₁ = 0)
    (hd₂ : d₂ ∘ₗ d₂ = 0) (hf₀ : f₀ ∘ₗ d₀ = d₁ ∘ₗ f₀) (hf₁ : f₁ ∘ₗ d₁ = d₂ ∘ₗ f₁)
    (hf₂ : f₂ ∘ₗ d₂ = d₀ ∘ₗ f₂)
    (hh₀ : f₁ ∘ₗ f₀ = d₂ ∘ₗ h₀ + h₀ ∘ₗ d₀) (hh₁ : f₂ ∘ₗ f₁ = d₀ ∘ₗ h₁ + h₁ ∘ₗ d₁)
    (hh₂ : f₀ ∘ₗ f₂ = d₁ ∘ₗ h₂ + h₂ ∘ₗ d₂)
    (hψ₀ : ∀ n ∈ ker d₀, ∃ m ∈ ker d₀, n - (f₂ ∘ₗ h₀ - h₁ ∘ₗ f₀) m ∈ range d₀)
    (hψ₀' : ∀ m ∈ ker d₀, (f₂ ∘ₗ h₀ - h₁ ∘ₗ f₀) m ∈ range d₀ → m ∈ range d₀)
    (hψ₁ : ∀ n ∈ ker d₁, ∃ m ∈ ker d₁, n - (f₀ ∘ₗ h₁ - h₂ ∘ₗ f₁) m ∈ range d₁)
    (hψ₁' : ∀ m ∈ ker d₁, (f₀ ∘ₗ h₁ - h₂ ∘ₗ f₁) m ∈ range d₁ → m ∈ range d₁)
    (hψ₂ : ∀ n ∈ ker d₂, ∃ m ∈ ker d₂, n - (f₁ ∘ₗ h₂ - h₀ ∘ₗ f₂) m ∈ range d₂)
    (hψ₂' : ∀ m ∈ ker d₂, (f₁ ∘ₗ h₂ - h₀ ∘ₗ f₂) m ∈ range d₂ → m ∈ range d₂) :
    Function.Exact (homologyMap f₀ hd₀ hd₁ hf₀) (homologyMap f₁ hd₁ hd₂ hf₁) ∧
      Function.Exact (homologyMap f₁ hd₁ hd₂ hf₁) (homologyMap f₂ hd₂ hd₀ hf₂) ∧
      Function.Exact (homologyMap f₂ hd₂ hd₀ hf₂) (homologyMap f₀ hd₀ hd₁ hf₀) :=
  ⟨exact_homologyMap_of_triangle hd₀ hd₁ hd₂ hf₀ hf₁ hf₂ hf₀ hh₀ hh₁ hh₂ hψ₀ hψ₁',
    exact_homologyMap_of_triangle hd₁ hd₂ hd₀ hf₁ hf₂ hf₀ hf₁ hh₁ hh₂ hh₀ hψ₁ hψ₂',
    exact_homologyMap_of_triangle hd₂ hd₀ hd₁ hf₂ hf₀ hf₁ hf₂ hh₂ hh₀ hh₁ hψ₂ hψ₀'⟩

end Cyclic

end LinearMap
