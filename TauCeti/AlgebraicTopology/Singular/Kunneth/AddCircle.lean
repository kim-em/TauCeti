/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.AddCircle
public import TauCeti.AlgebraicTopology.Singular.Kunneth.Sphere
import TauCeti.AlgebraicTopology.Cohomology.AddCircle
import scripts.DocRoles

set_option doc.verso true

/-!
# The homology of $`(\mathbb{R} / p\mathbb{Z}) \times B`

For $`p > 0`, a point $`s_0` of the circle $`\mathbb{R} / p\mathbb{Z}` and any space $`B`, the
integral homology of $`(\mathbb{R} / p\mathbb{Z}) \times B` splits as

$`H_{1+n}((\mathbb{R} / p\mathbb{Z}) \times B; \mathbb{Z}) \simeq H_{1+n}(B; \mathbb{Z}) \times H_n(B; \mathbb{Z})`,

the inverse of $`(a, c) \mapsto (s_0, \cdot)_* a + [\mathbb{R} / p\mathbb{Z}] \times c`
({forward}`TopCat.singularHomologyAddCircleProdMap`), where $`[\mathbb{R} / p\mathbb{Z}]`, i.e.
{name}`AddCircle.fundamentalClass` of $`p`, is the circuit class
({forward}`TopCat.singularHomologyAddCircleProdEquiv`). Torsion of $`B` is kept. This is the
homology counterpart of the decomposition of the cohomology of
$`(\mathbb{R} / p\mathbb{Z}) \times Y` ({name}`TopCat.singularCohomologyAddCircleProdSlantEquiv`),
and it is the case $`d = 0` of the splitting for a sphere factor
({name}`TopCat.singularHomologySphereProdEquiv`), carried along a homeomorphism of the unit circle
with $`\mathbb{R} / p\mathbb{Z}` that sends the standard generator of $`H_1(S^1; \mathbb{Z})` to the
circuit class ({name}`AddCircle.exists_iso_sphere`).

Consequently:

* the first component of the inverse is the projection to $`B`
  ({forward}`TopCat.fst_singularHomologyAddCircleProdEquiv_symm_apply`);
* crossing with the circuit class, $`c \mapsto [\mathbb{R} / p\mathbb{Z}] \times c`, is injective
  ({forward}`TopCat.injective_singularHomologyCrossBilinear_addCircleFundamentalClass`);
* its image consists of the classes whose projection to $`B` vanishes
  ({forward}`TopCat.mem_range_singularHomologyCrossBilinear_addCircleFundamentalClass_iff`).

For a mapping torus $`B = Y_{\varphi}` and $`n = 1`, the cross map
$`H_1(Y_{\varphi}; \mathbb{Z}) \to H_2((\mathbb{R} / p\mathbb{Z}) \times Y_{\varphi}; \mathbb{Z})`,
which sends the class of a closed orbit to the class of its orbit torus, is therefore injective,
torsion classes included; so a series of curve counts indexed by $`H_2` of the suspension that is
supported on cross classes determines its coefficients indexed by $`H_1(Y_{\varphi}; \mathbb{Z})`.

## References

* A. Hatcher, [_Algebraic Topology_](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.B, the Künneth formula.
-/

public section

noncomputable section

open CategoryTheory TauCeti

namespace TopCat

variable {p : ℝ} [Fact (0 < p)] (B : Type) [TopologicalSpace B]

/-- The map
$`H_m(B; \mathbb{Z}) \times H_n(B; \mathbb{Z}) \to H_m((\mathbb{R} / p\mathbb{Z}) \times B; \mathbb{Z})`,
$`m = 1 + n`, of the Künneth splitting for a circle factor:
$`(a, c) \mapsto (s_0, \cdot)_* a + [\mathbb{R} / p\mathbb{Z}] \times c`, where {lean}`s₀` is a
point of the circle and $`[\mathbb{R} / p\mathbb{Z}]`, i.e. {name}`AddCircle.fundamentalClass` of
$`p`, its circuit class. It is $`\mathbb{Z}`-linear. -/
def singularHomologyAddCircleProdMap (s₀ : AddCircle p) (n : ℕ) :=
  -- the type is inferred: written out as `_ × _ →ₗ[ℤ] _`, the source would carry the `ℤ`-module
  -- structure `AddCommGroup.toIntModule` rather than the product structure `Prod.instModule` of
  -- `LinearMap.coprod`, and the two agree only up to unfolding
  LinearMap.coprod
    (ContinuousMap.singularHomologyMap ℤ (1 + n)
      ((ContinuousMap.const B s₀).prodMk (ContinuousMap.id B)))
    (singularHomologyCrossBilinear ℤ (of (AddCircle p)) (of B) 1 n (1 + n) rfl
      (AddCircle.fundamentalClass p))

variable {B} in
omit [Fact (0 < p)] in
/-- The splitting map sends $`(a, c)` to $`(s_0, \cdot)_* a + [\mathbb{R} / p\mathbb{Z}] \times c`.
-/
@[simp]
theorem singularHomologyAddCircleProdMap_apply (s₀ : AddCircle p) {n : ℕ}
    (x : ((singularChains ℤ).obj (of B)).homology (1 + n) ×
      ((singularChains ℤ).obj (of B)).homology n) :
    singularHomologyAddCircleProdMap B s₀ n x =
      ContinuousMap.singularHomologyMap ℤ (1 + n)
          ((ContinuousMap.const B s₀).prodMk (ContinuousMap.id B)) x.1 +
        singularHomologyCrossBilinear ℤ (of (AddCircle p)) (of B) 1 n (1 + n) rfl
          (AddCircle.fundamentalClass p) x.2 := by
  rw [singularHomologyAddCircleProdMap, LinearMap.coprod_apply]

/-- The splitting map is bijective: it is the splitting for the unit circle
({name}`TopCat.bijective_singularHomologySphereProdMap`) followed by a homeomorphism
$`S^1 \times B \simeq_t (\mathbb{R} / p\mathbb{Z}) \times B` carrying the standard generator to the
circuit class. -/
private lemma bijective_singularHomologyAddCircleProdMap (s₀ : AddCircle p) (n : ℕ) :
    Function.Bijective (singularHomologyAddCircleProdMap B s₀ n) := by
  obtain ⟨e, he⟩ := AddCircle.exists_iso_sphere p
  let h : (sphere.{0} 1 × B) ≃ₜ (AddCircle p × B) := (homeoOfIso e).prodCongr (Homeomorph.refl B)
  have hcomp : singularHomologyAddCircleProdMap B s₀ n =
      ContinuousMap.singularHomologyMap ℤ (1 + n) h.toContinuousMap ∘ₗ
        singularHomologySphereProdMap ℤ B (e.inv s₀) n := by
    ext x
    · simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.coe_inl,
        singularHomologyAddCircleProdMap_apply, map_zero, add_zero,
        singularHomologySphereProdMap_apply]
      rw [← ContinuousMap.singularHomologyMap_comp]
      congr 2
      ext b
      · exact (ConcreteCategory.congr_hom e.inv_hom_id s₀).symm
      · rfl
    · -- `he` is stated through the singular homology functor with coefficients `𝟙_ (ModuleCat ℤ)`,
      -- which is `ModuleCat.of ℤ ℤ` by definition
      have he' : ContinuousMap.singularHomologyMap ℤ 1 e.hom.hom
          (singularHomologyTopCatSphereGenerator ℤ 0) = AddCircle.fundamentalClass p := by
        rw [ContinuousMap.singularHomologyMap_eq_singularHomologyFunctor_map]
        exact he
      have hnat := singularHomologyCrossBilinear_naturality ℤ e.hom (𝟙 (of B)) 1 n (1 + n) rfl
        (singularHomologyTopCatSphereGenerator ℤ 0) x
      rw [hom_id, ContinuousMap.singularHomologyMap_id, he'] at hnat
      simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.coe_inr,
        singularHomologyAddCircleProdMap_apply, map_zero, zero_add,
        singularHomologySphereProdMap_apply]
      exact hnat.symm
  rw [hcomp]
  exact (h.toHomotopyEquiv.bijective_singularHomologyMap ℤ (1 + n)).comp
    (bijective_singularHomologySphereProdMap ℤ B _ n)

/-- *The Künneth splitting of $`H_{1+n}((\mathbb{R} / p\mathbb{Z}) \times B; \mathbb{Z})`*: for a
point {lean}`s₀` of the circle, the map
$`(a, c) \mapsto (s_0, \cdot)_* a + [\mathbb{R} / p\mathbb{Z}] \times c` is an isomorphism
$`H_{1+n}(B; \mathbb{Z}) \times H_n(B; \mathbb{Z}) \simeq H_{1+n}((\mathbb{R} / p\mathbb{Z}) \times B; \mathbb{Z})`,
torsion of {lean}`B` included, where $`[\mathbb{R} / p\mathbb{Z}]`, i.e.
{name}`AddCircle.fundamentalClass` of $`p`, is the circuit class. -/
def singularHomologyAddCircleProdEquiv (s₀ : AddCircle p) (n : ℕ) :
    (((singularChains ℤ).obj (of B)).homology (1 + n) ×
        ((singularChains ℤ).obj (of B)).homology n) ≃+
      ((singularChains ℤ).obj (of (AddCircle p × B))).homology (1 + n) :=
  AddEquiv.ofBijective (singularHomologyAddCircleProdMap B s₀ n)
    (bijective_singularHomologyAddCircleProdMap B s₀ n)

variable {B} in
/-- The splitting equivalence is the splitting map {name}`TopCat.singularHomologyAddCircleProdMap`.
-/
@[simp]
theorem singularHomologyAddCircleProdEquiv_apply (s₀ : AddCircle p) {n : ℕ}
    (x : ((singularChains ℤ).obj (of B)).homology (1 + n) ×
      ((singularChains ℤ).obj (of B)).homology n) :
    singularHomologyAddCircleProdEquiv B s₀ n x = singularHomologyAddCircleProdMap B s₀ n x := by
  rw [singularHomologyAddCircleProdEquiv, AddEquiv.ofBijective_apply]

variable {B} in
/-- The first component of the inverse of the splitting is the projection to {lean}`B`. -/
@[simp]
theorem fst_singularHomologyAddCircleProdEquiv_symm_apply (s₀ : AddCircle p) {n : ℕ}
    (y : ((singularChains ℤ).obj (of (AddCircle p × B))).homology (1 + n)) :
    ((singularHomologyAddCircleProdEquiv B s₀ n).symm y).1 =
      ContinuousMap.singularHomologyMap ℤ (1 + n) (ContinuousMap.snd : C(AddCircle p × B, B))
        y := by
  conv_rhs => rw [← (singularHomologyAddCircleProdEquiv B s₀ n).apply_symm_apply y]
  rw [singularHomologyAddCircleProdEquiv_apply, singularHomologyAddCircleProdMap_apply, map_add,
    singularHomologyMap_snd_singularHomologyCrossBilinear_eq_zero ℤ rfl one_ne_zero, add_zero,
    ← ContinuousMap.singularHomologyMap_comp]
  have hsnd : (ContinuousMap.snd : C(AddCircle p × B, B)).comp
      ((ContinuousMap.const B s₀).prodMk (ContinuousMap.id B)) = ContinuousMap.id B := by
    ext; rfl
  rw [hsnd, ContinuousMap.singularHomologyMap_id]

/-- *Crossing with the circuit class is injective*: $`c \mapsto [\mathbb{R} / p\mathbb{Z}] \times c`
is an injective map
$`H_n(B; \mathbb{Z}) \to H_{1+n}((\mathbb{R} / p\mathbb{Z}) \times B; \mathbb{Z})`, torsion classes
included. For a mapping torus $`B = Y_{\varphi}` and $`n = 1` this is the injectivity of the cross
map
$`H_1(Y_{\varphi}; \mathbb{Z}) \to H_2((\mathbb{R} / p\mathbb{Z}) \times Y_{\varphi}; \mathbb{Z})`.
-/
theorem injective_singularHomologyCrossBilinear_addCircleFundamentalClass (n : ℕ) :
    Function.Injective (singularHomologyCrossBilinear ℤ (of (AddCircle p)) (of B) 1 n (1 + n) rfl
      (AddCircle.fundamentalClass p)) := by
  have key (c : ((singularChains ℤ).obj (of B)).homology n) :
      singularHomologyAddCircleProdEquiv B (0 : AddCircle p) n (0, c) =
        singularHomologyCrossBilinear ℤ (of (AddCircle p)) (of B) 1 n (1 + n) rfl
          (AddCircle.fundamentalClass p) c := by
    rw [singularHomologyAddCircleProdEquiv_apply, singularHomologyAddCircleProdMap_apply, map_zero,
      zero_add]
  intro c c' h
  exact congrArg Prod.snd
    ((singularHomologyAddCircleProdEquiv B 0 n).injective ((key c).trans (h.trans (key c').symm)))

variable {B} in
/-- *The cross products with the circuit class are the classes killed by the projection*: a class of
$`H_{1+n}((\mathbb{R} / p\mathbb{Z}) \times B; \mathbb{Z})` is
$`[\mathbb{R} / p\mathbb{Z}] \times c` for some $`c \in H_n(B; \mathbb{Z})` exactly when its image
in $`H_{1+n}(B; \mathbb{Z})` vanishes. -/
theorem mem_range_singularHomologyCrossBilinear_addCircleFundamentalClass_iff {n : ℕ}
    (y : ((singularChains ℤ).obj (of (AddCircle p × B))).homology (1 + n)) :
    y ∈ LinearMap.range (singularHomologyCrossBilinear ℤ (of (AddCircle p)) (of B) 1 n (1 + n) rfl
        (AddCircle.fundamentalClass p)) ↔
      ContinuousMap.singularHomologyMap ℤ (1 + n) (ContinuousMap.snd : C(AddCircle p × B, B)) y =
        0 := by
  refine ⟨?_, fun h ↦ ⟨((singularHomologyAddCircleProdEquiv B 0 n).symm y).2, ?_⟩⟩
  · rintro ⟨c, rfl⟩
    exact singularHomologyMap_snd_singularHomologyCrossBilinear_eq_zero ℤ rfl one_ne_zero _ c
  · rw [← fst_singularHomologyAddCircleProdEquiv_symm_apply (B := B) 0] at h
    conv_rhs => rw [← (singularHomologyAddCircleProdEquiv B 0 n).apply_symm_apply y,
      singularHomologyAddCircleProdEquiv_apply, singularHomologyAddCircleProdMap_apply, h, map_zero,
      zero_add]

end TopCat
