/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.BasicOpen
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Functor
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Pullback
public import TauCeti.RingTheory.TensorProduct.IsBaseChange
import scripts.DocRoles

set_option doc.verso true

/-!
# Base change of the sections of twisting sheaves over standard opens

Let $`f \colon \mathcal{A} \to \mathcal{B}` be a graded ring homomorphism over a coefficient
extension $`R \to S` which is a base change in every degree: each component
$`\mathcal{A}_j \to \mathcal{B}_j` exhibits $`\mathcal{B}_j` as $`S \otimes_{R} \mathcal{A}_j`. For
$`a` homogeneous of positive degree, this file proves that pulling back sections of the twisting
sheaf $`\mathcal{O}(n)` along {name (full := AlgebraicGeometry.Proj.map)}`Proj.map` $`f`,

$`\Gamma(D_+(a), \mathcal{O}_{\operatorname{Proj} \mathcal{A}}(n)) \to \Gamma(D_+(f a), \mathcal{O}_{\operatorname{Proj} \mathcal{B}}(n))`,

is a base change along the map of functions
$`\Gamma(D_+(a), \mathcal{O}) \to \Gamma(D_+(f a), \mathcal{O})`
({forward}`AlgebraicGeometry.Proj.twistingSheaf.isBaseChange_comap_basicOpen`), for every
$`n \in \mathbb{Z}`. For $`n = 0` this is the base change of homogeneous localizations
{name}`HomogeneousLocalization.Away.baseChangeEquiv`; the argument here works with the description
of the sections over $`D_+(a)` as fractions $`r / a^k`
({name (full := AlgebraicGeometry.Proj.twistingSheaf.exists_eq_const_basicOpen)}`exists_eq_const_basicOpen`)
and of their vanishing
({name (full := AlgebraicGeometry.Proj.twistingSheaf.const_eq_zero_iff)}`const_eq_zero_iff`).

Since the sections of the pullback $`\operatorname{Proj.map}(f)^{*} \mathcal{O}(n)` over the affine
open $`D_+(f a)` are also the base change of $`\Gamma(D_+(a), \mathcal{O}(n))`, the
comparison $`\operatorname{Proj.map}(f)^{*} \mathcal{O}(n) \to \mathcal{O}(n)`
({name}`AlgebraicGeometry.Proj.pullbackTwistingSheafMap`) is bijective over every $`D_+(f a)`, hence
an isomorphism, when $`f` exhibits $`B` as the base change $`S \otimes_{R} A`
({forward}`AlgebraicGeometry.Proj.isIso_pullbackTwistingSheafMap_of_isBaseChange`). Unlike
{name}`AlgebraicGeometry.Proj.isIso_pullbackTwistingSheafMap`, this needs no element of degree one:
$`\mathcal{O}(n)` need not be invertible. It is the affine input for the compatibility of the
relative $`\operatorname{Proj}` with base change on twisting sheaves.

The proof puts an element of $`\Gamma(D_+(f a), \mathcal{O}) \otimes \Gamma(D_+(a), \mathcal{O}(n))`
over a common denominator $`a^k`, with numerator in $`S \otimes_{R} \mathcal{A}_j`. Injectivity then
reduces to the injectivity of $`S \otimes_{R} \mathcal{A}_j \to \mathcal{B}_j`.

## Main results

* {forward}`AlgebraicGeometry.Proj.twistingSheaf.isBaseChange_comap_basicOpen`: on standard opens,
  pulling back sections of $`\mathcal{O}(n)` along a degreewise base change is a base change.
* {forward}`AlgebraicGeometry.Proj.isIso_pullbackTwistingSheafMap_of_isBaseChange`: along a base
  change of graded rings, the twisting sheaves pull back to the twisting sheaves.

## References

* [Stacks, Lemma 27.11.6 (01N2)](https://stacks.math.columbia.edu/tag/01N2)

Adapted from the [relative Proj base-change
formalization](https://github.com/roed-math/TauCeti-w2-fresh/tree/8bf602f6c2bed52e7e390df1ba2c2de30f8a6dfb)
by [roed-math](https://github.com/roed-math).
-/

public section

noncomputable section

open CategoryTheory TopologicalSpace HomogeneousLocalization
open scoped TensorProduct

namespace AlgebraicGeometry.Proj.twistingSheaf

universe u

section

variable {A : Type*} {σ : Type*} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
  {𝒜 : ℕ → σ} [GradedRing 𝒜] {n : ℤ} {a : A} {d : ℕ}

/-- The section $`r / a^k` of $`\mathcal{O}(n)` over $`D_+(a)`, for {lean}`r` homogeneous of degree
$`k d + n`. -/
private abbrev fracPow (ha : a ∈ 𝒜 d) (k j : ℕ) (h : (j : ℤ) = (k * d : ℕ) + n) (r : A)
    (hr : r ∈ 𝒜 j) : Γ(twistingSheaf 𝒜 n, basicOpen 𝒜 a) :=
  const h r (a ^ k) hr (by simpa [mul_comm] using SetLike.pow_mem_graded k ha) (basicOpen 𝒜 a)
    fun x hx hak ↦ hx (x.isPrime.mem_of_pow_mem k hak)

/-- The fractions $`r / a^k`, $`r \in \mathcal{A} j`, as an additive map. -/
private def fracPowHom (ha : a ∈ 𝒜 d) (k j : ℕ) (h : (j : ℤ) = (k * d : ℕ) + n) :
    𝒜 j →+ Γ(twistingSheaf 𝒜 n, basicOpen 𝒜 a) where
  toFun r := fracPow ha k j h r r.property
  map_zero' := const_zero ..
  map_add' _ _ := (const_add ..).symm

/-- The function $`y / a^l` on $`D_+(a)` multiplies the section $`x / a^k` of $`\mathcal{O}(n)` to
$`(y x) / a^{l+k}`. -/
private theorem awayToSection_mk_smul_fracPow (ha : a ∈ 𝒜 d) (l k j : ℕ)
    (h : (j : ℤ) = (k * d : ℕ) + n) (h' : ((l * d + j : ℕ) : ℤ) = ((l + k) * d : ℕ) + n)
    (y x : A) (hy : y ∈ 𝒜 (l * d)) (hx : x ∈ 𝒜 j) :
    awayToSection 𝒜 a (Away.mk 𝒜 ha l y hy) • fracPow ha k j h x hx =
      fracPow ha (l + k) (l * d + j) h' (y * x) (SetLike.mul_mem_graded hy hx) := by
  refine ext fun z ↦ (mul_sectionsLinearEquivTwistingSheafZero_apply _ _ z).symm.trans ?_
  -- Under `Γ(D₊(a), 𝒪) ≃ Γ(D₊(a), 𝒪(0))`, the function `y / aˡ` is the fraction `y / aˡ`.
  rw [show sectionsLinearEquivTwistingSheafZero 𝒜 _ (awayToSection 𝒜 a (Away.mk 𝒜 ha l y hy)) =
    fracPow (n := 0) ha l (l * d) (by simp) y hy from ext fun _ ↦ rfl]
  erw [mul_const, const_apply, const_apply]
  exact congrArg _ (Subtype.ext (pow_add ..).symm)

end

-- Both projective spectra lie in `Scheme.{u}`; the coefficient rings have arbitrary universes.
variable {R S : Type*} {A B : Type u} [CommRing R] [CommRing S] [Algebra R S]
  [CommRing A] [Algebra R A]
  [CommRing B] [Algebra R B] [Algebra S B] [IsScalarTower R S B]
  {𝒜 : ℕ → Submodule R A} [GradedAlgebra 𝒜] {ℬ : ℕ → Submodule S B} [GradedAlgebra ℬ]
  (f : 𝒜 →+*ᵍ ℬ) (hf : HomogeneousIdeal.irrelevant ℬ ≤ (HomogeneousIdeal.irrelevant 𝒜).map f)
  (φ : ∀ j, 𝒜 j →ₗ[R] ℬ j) (hφ : ∀ j x, (φ j x : B) = f x)
  {a : A} {d : ℕ} (ha : a ∈ 𝒜 d) (hd : 0 < d) (n : ℤ)

variable (ℬ) in
/-- The image of $`s : S` as a function on $`D_+(b)`. -/
private abbrev coeff (b : B) : S →+* Γ(Proj ℬ, basicOpen ℬ b) :=
  (awayToSection ℬ b).hom.comp (algebraMap S (Away ℬ b))

variable [Algebra Γ(Proj 𝒜, basicOpen 𝒜 a) Γ(Proj ℬ, basicOpen ℬ (f a))]
  (halg : ∀ c, algebraMap Γ(Proj 𝒜, basicOpen 𝒜 a) Γ(Proj ℬ, basicOpen ℬ (f a)) c =
    (map f hf).appLE _ _ (map_preimage_basicOpen f hf a).ge c)

include halg hφ in
/-- The scalar $`r : R` acts on $`D_+(f a)` through either coefficient ring. -/
private theorem coeff_smul (r : R) (s : S) :
    coeff ℬ (f a) (r • s) =
      algebraMap Γ(Proj 𝒜, basicOpen 𝒜 a) _ (awayToSection 𝒜 a (Away.mk 𝒜 ha 0 (algebraMap R A r)
        (by simpa using SetLike.algebraMap_mem_graded 𝒜 r))) * coeff ℬ (f a) s := by
  have hfR (r : R) : f (algebraMap R A r) = algebraMap R B r := by
    have h1 : (1 : A) ∈ 𝒜 0 := SetLike.GradedOne.one_mem
    have e : (⟨algebraMap R A r, SetLike.algebraMap_mem_graded 𝒜 r⟩ : 𝒜 0) = r • ⟨1, h1⟩ :=
      Subtype.ext (Algebra.algebraMap_eq_smul_one r)
    rw [← hφ 0 ⟨_, SetLike.algebraMap_mem_graded 𝒜 r⟩, e, map_smul,
      Submodule.coe_smul_of_tower, hφ, map_one, Algebra.algebraMap_eq_smul_one]
  rw [halg, ← CommRingCat.comp_apply, awayToSection_comp_appLE _ _ ha, CommRingCat.comp_apply,
    CommRingCat.ofHom_apply, Away.map_mk, RingHom.comp_apply, RingHom.comp_apply, ← map_mul]
  -- The numerator `f r = (r : S)` makes the scalar the exponent-zero fraction of `(r : S)`.
  simp only [hfR, IsScalarTower.algebraMap_apply R S B, Away.mk_zero_eq_algebraMap, ← map_mul,
    Algebra.smul_def]

include halg hφ in
/-- Scalars of {lean}`R` move across the tensor product of the fractions $`s \otimes r / a^k`. -/
private theorem coeff_smul_tmul (k j : ℕ) (h : (j : ℤ) = (k * d : ℕ) + n) (r : R) (s : S)
    (x : 𝒜 j) :
    coeff ℬ (f a) (r • s) ⊗ₜ[Γ(Proj 𝒜, basicOpen 𝒜 a)] fracPowHom ha k j h x =
      coeff ℬ (f a) s ⊗ₜ fracPowHom ha k j h (r • x) := by
  rw [coeff_smul f hf φ hφ ha halg, ← Algebra.smul_def, TensorProduct.smul_tmul]
  congr 1
  -- Unpack the private additive map to compare the fraction representatives.
  change _ • fracPow ha k j h x x.property = fracPow ha k j h _ (r • x).property
  exact (awayToSection_mk_smul_fracPow ha 0 k j h (by simpa using h) _ _ _ x.property).trans
    (const_ext (by simp [Algebra.smul_def]))

/-- The elements $`\sum s \otimes r / a^k` of
$`\Gamma(D_+(f a), \mathcal{O}) \otimes \Gamma(D_+(a), \mathcal{O}(n))`, for
$`\sum s \otimes r \in S \otimes_{R} \mathcal{A}_j`.
-/
private def theta (k j : ℕ) (h : (j : ℤ) = (k * d : ℕ) + n) :
    S ⊗[R] 𝒜 j →+ Γ(Proj ℬ, basicOpen ℬ (f a)) ⊗[Γ(Proj 𝒜, basicOpen 𝒜 a)]
      Γ(twistingSheaf 𝒜 n, basicOpen 𝒜 a) :=
  TensorProduct.liftAddHom
    { toFun s :=
        (TensorProduct.mk _ _ _ (coeff ℬ (f a) s)).toAddMonoidHom.comp (fracPowHom ha k j h)
      map_zero' := by ext; simp
      map_add' _ _ := by ext; simp }
    fun r s x ↦ coeff_smul_tmul f hf φ hφ ha n halg k j h r s x

private theorem theta_tmul (k j : ℕ) (h : (j : ℤ) = (k * d : ℕ) + n) (s : S) (x : 𝒜 j) :
    theta f hf φ hφ ha n halg k j h (s ⊗ₜ x) = coeff ℬ (f a) s ⊗ₜ fracPowHom ha k j h x :=
  TensorProduct.liftAddHom_tmul ..

/-- Multiplication by $`a^N`, from $`\mathcal{A}_j` to $`\mathcal{A}_J`, $`J = N d + j`. -/
private def mulPow (N j J : ℕ) (hJ : N * d + j = J) : 𝒜 j →ₗ[R] 𝒜 J :=
  (LinearEquiv.ofEq _ _ (congrArg 𝒜 hJ)).toLinearMap ∘ₗ DirectSum.gMulLHom R (fun i ↦ 𝒜 i)
    ⟨a ^ N, by simpa [mul_comm] using SetLike.pow_mem_graded N ha⟩

/-- Raising the denominator $`a^k` to $`a^{k+N}` does not change the elements
$`\sum s \otimes r / a^k`. -/
private theorem theta_mulPow (k j N J K : ℕ) (h : (j : ℤ) = (k * d : ℕ) + n)
    (hJ : N * d + j = J) (hK : k + N = K) (h' : (J : ℤ) = (K * d : ℕ) + n) (t : S ⊗[R] 𝒜 j) :
    theta f hf φ hφ ha n halg K J h' ((mulPow ha N j J hJ).baseChange S t) =
      theta f hf φ hφ ha n halg k j h t := by
  subst hK
  induction t using TensorProduct.inductionOn with
  | add t t' ht ht' => rw [map_add, map_add, ht, ht', map_add]
  | tmul s x =>
    rw [LinearMap.baseChange_tmul, theta_tmul, theta_tmul]
    congr 1
    -- Unpack the private additive and linear maps to compare their fraction representatives.
    change fracPow ha (k + N) J h' (a ^ N * x) (mulPow ha N j J hJ x).property =
      fracPow ha k j h x x.property
    exact const_ext (by ring)

omit [GradedAlgebra ℬ] [Algebra Γ(Proj 𝒜, basicOpen 𝒜 a) Γ(Proj ℬ, basicOpen ℬ (f a))] in
include hφ in
/-- The numerators of {name}`mulPow` are multiplied by $`f(a)^N` in {lean}`B`. -/
private theorem coe_liftBaseChange_mulPow (N j J : ℕ) (hJ : N * d + j = J)
    (t : S ⊗[R] 𝒜 j) :
    (((φ J).liftBaseChange S ((mulPow ha N j J hJ).baseChange S t) : ℬ J) : B) =
      f a ^ N * (((φ j).liftBaseChange S t : ℬ j) : B) := by
  induction t using TensorProduct.inductionOn with
  | add t t' ht ht' => simp only [map_add, Submodule.coe_add, ht, ht', mul_add]
  | tmul s x =>
    simp only [LinearMap.baseChange_tmul, LinearMap.liftBaseChange_tmul, Submodule.coe_smul, hφ,
      mul_smul_comm]
    -- The graded product `gMulLHom` computes the product `aᴺ x` of representatives in `A`.
    rw [show ((mulPow ha N j J hJ x : 𝒜 J) : A) = a ^ N * x from rfl, map_mul, map_pow]

omit [Algebra Γ(Proj 𝒜, basicOpen 𝒜 a) Γ(Proj ℬ, basicOpen ℬ (f a))] in
include hφ in
/-- The function $`(\sum s \cdot f(y)) / f(a)^l` on $`D_+(f a)` is $`\sum s \cdot (y / a^l)`. -/
private theorem awayToSection_mk_liftBaseChange (l : ℕ) (s : S) (y : 𝒜 (l * d)) :
    awayToSection ℬ (f a) (Away.mk ℬ (Graded.map_mem f ha) l _
        ((φ (l * d)).liftBaseChange S (s ⊗ₜ y)).property) =
      coeff ℬ (f a) s * (map f hf).appLE _ _ (map_preimage_basicOpen f hf a).ge
        (awayToSection 𝒜 a (Away.mk 𝒜 ha l y y.property)) := by
  rw [← CommRingCat.comp_apply, awayToSection_comp_appLE _ _ ha, CommRingCat.comp_apply,
    CommRingCat.ofHom_apply, Away.map_mk, RingHom.comp_apply, ← map_mul]
  refine congrArg _ (HomogeneousLocalization.val_injective _ ?_)
  simp only [← Algebra.smul_def, HomogeneousLocalization.val_smul, Away.val_mk,
    Localization.smul_mk, LinearMap.liftBaseChange_tmul, Submodule.coe_smul, hφ]

include halg in
/-- A product $`(\sum s \cdot f(y)) / f(a)^l \otimes x / a^k` is $`\sum s \otimes y x / a^{l+k}`. -/
private theorem awayToSection_mk_tmul_eq_theta (l k j : ℕ) (h : (j : ℤ) = (k * d : ℕ) + n)
    (hJ : ((l * d + j : ℕ) : ℤ) = ((l + k) * d : ℕ) + n) (x : A) (hx : x ∈ 𝒜 j)
    (u : S ⊗[R] 𝒜 (l * d)) :
    awayToSection ℬ (f a) (Away.mk ℬ (Graded.map_mem f ha) l _
        ((φ (l * d)).liftBaseChange S u).property) ⊗ₜ[Γ(Proj 𝒜, basicOpen 𝒜 a)]
        fracPow ha k j h x hx =
      theta f hf φ hφ ha n halg (l + k) (l * d + j) hJ
        (((DirectSum.gMulLHom R (fun i ↦ 𝒜 i)).flip ⟨x, hx⟩).baseChange S u) := by
  induction u using TensorProduct.inductionOn with
  | add u u' hu hu' =>
    have e : Away.mk ℬ (Graded.map_mem f ha) l _ ((φ (l * d)).liftBaseChange S (u + u')).property =
        Away.mk ℬ (Graded.map_mem f ha) l _ ((φ (l * d)).liftBaseChange S u).property +
        Away.mk ℬ (Graded.map_mem f ha) l _ ((φ (l * d)).liftBaseChange S u').property := by
      have := map_add (Away.mkLinearMap (Graded.map_mem f ha) l)
        ((φ (l * d)).liftBaseChange S u) ((φ (l * d)).liftBaseChange S u')
      simp only [Away.mkLinearMap_apply] at this
      simpa only [map_add] using this
    rw [e, map_add, TensorProduct.add_tmul, hu, hu', map_add, map_add]
  | tmul s y =>
    rw [awayToSection_mk_liftBaseChange f hf φ hφ ha l s y, LinearMap.baseChange_tmul,
      theta_tmul, mul_comm, ← halg, ← Algebra.smul_def, TensorProduct.smul_tmul]
    congr 1
    exact awayToSection_mk_smul_fracPow ha l k j h hJ y x y.property hx

include hd in
/-- Every element of $`\Gamma(D_+(f a), \mathcal{O}) \otimes \Gamma(D_+(a), \mathcal{O}(n))` is of
the form $`\sum s \otimes r / a^k`. -/
private theorem exists_eq_theta
    (hsurj : ∀ j, Function.Surjective ((φ j).liftBaseChange S))
    (z : Γ(Proj ℬ, basicOpen ℬ (f a)) ⊗[Γ(Proj 𝒜, basicOpen 𝒜 a)]
      Γ(twistingSheaf 𝒜 n, basicOpen 𝒜 a)) :
    ∃ (k j : ℕ) (h : (j : ℤ) = (k * d : ℕ) + n) (t : S ⊗[R] 𝒜 j),
      z = theta f hf φ hφ ha n halg k j h t := by
  induction z using TensorProduct.inductionOn with
  | add z z' hz hz' =>
    obtain ⟨k, j, h, t, rfl⟩ := hz
    obtain ⟨k', j', h', t', rfl⟩ := hz'
    have hJ : k * d + j' = k' * d + j := by zify; push_cast at h h'; linarith
    have hJK : ((k' * d + j : ℕ) : ℤ) = ((k + k') * d : ℕ) + n := by push_cast at h ⊢; linarith
    refine ⟨k + k', k' * d + j, hJK, (mulPow ha k' j _ rfl).baseChange S t +
      (mulPow ha k j' _ hJ).baseChange S t', ?_⟩
    rw [map_add, theta_mulPow f hf φ hφ ha n halg k j k' _ _ h rfl rfl hJK,
      theta_mulPow f hf φ hφ ha n halg k' j' k _ _ h' hJ (Nat.add_comm _ _) hJK]
  | tmul c m =>
    obtain ⟨k, j, h, x, hx, rfl⟩ := exists_eq_const_basicOpen ha hd m
    obtain ⟨c, rfl⟩ := (basicOpenIsoAway ℬ (f a) (Graded.map_mem f ha)
      hd).commRingCatIsoToRingEquiv.surjective c
    obtain ⟨l, y, hy, rfl⟩ := Away.mk_surjective ℬ (Graded.map_mem f ha) c
    obtain ⟨u, hu⟩ := hsurj (l * d) ⟨y, hy⟩
    obtain rfl : ((φ (l * d)).liftBaseChange S u : B) = y := congrArg Subtype.val hu
    have hJ : ((l * d + j : ℕ) : ℤ) = ((l + k) * d : ℕ) + n := by push_cast at h ⊢; linarith
    refine ⟨l + k, l * d + j, hJ,
      ((DirectSum.gMulLHom R (fun i ↦ 𝒜 i)).flip ⟨x, hx⟩).baseChange S u, ?_⟩
    exact awayToSection_mk_tmul_eq_theta f hf φ hφ ha n halg l k j h hJ x hx u

variable [Module Γ(Proj 𝒜, basicOpen 𝒜 a) Γ(twistingSheaf ℬ n, basicOpen ℬ (f a))]
  [IsScalarTower Γ(Proj 𝒜, basicOpen 𝒜 a) Γ(Proj ℬ, basicOpen ℬ (f a))
    Γ(twistingSheaf ℬ n, basicOpen ℬ (f a))]
  (ψ : Γ(twistingSheaf 𝒜 n, basicOpen 𝒜 a) →ₗ[Γ(Proj 𝒜, basicOpen 𝒜 a)]
    Γ(twistingSheaf ℬ n, basicOpen ℬ (f a)))
  (hψ : ∀ s, ψ s = comap f hf (fun _ hy ↦ (map_preimage_basicOpen f hf a).ge hy) s)

include hψ in
/-- The base change of {lean}`ψ` sends $`\sum s \otimes r / a^k` to the fraction
$`(\sum s \cdot f(r)) / f(a)^k`. -/
private theorem liftBaseChange_theta (k j : ℕ) (h : (j : ℤ) = (k * d : ℕ) + n)
    (t : S ⊗[R] 𝒜 j) :
    ψ.liftBaseChange _ (theta f hf φ hφ ha n halg k j h t) =
      fracPow (Graded.map_mem f ha) k j h _ ((φ j).liftBaseChange S t).property := by
  induction t using TensorProduct.inductionOn with
  | add t t' ht ht' => rw [map_add, map_add, ht, ht', map_add]; exact const_add ..
  | tmul s x =>
    rw [theta_tmul, LinearMap.liftBaseChange_tmul, hψ]
    refine (congrArg (coeff ℬ (f a) s • ·) (comap_const f hf _ h _ _ x.property
      (by simpa [mul_comm] using SetLike.pow_mem_graded k ha)
      fun y (hy : y ∈ basicOpen 𝒜 a) hak ↦ hy (y.isPrime.mem_of_pow_mem k hak))).trans ?_
    -- The coefficient `s` is the function `s / (f a)⁰` on `D₊(f a)`.
    rw [RingHom.comp_apply, ← Away.mk_zero_eq_algebraMap (Graded.map_mem f ha)]
    refine (congrArg (_ • ·) (const_ext (by rw [map_pow]) : _ = fracPow (Graded.map_mem f ha) k j h
      (f x) (Graded.map_mem f x.property))).trans <|
        (awayToSection_mk_smul_fracPow _ 0 k j h (by simpa using h) ..).trans ?_
    exact const_ext (by simp [hφ, Algebra.smul_def])

include hφ ha halg hψ hd in
/-- *Pulling back sections of $`\mathcal{O}(n)` over a standard open is a base change.* Let
{lean}`f : 𝒜 →+*ᵍ ℬ` be a graded ring homomorphism over $`R \to S` which exhibits each
$`\mathcal{B}_j` as the base change $`S \otimes_{R} \mathcal{A}_j` (through the components
$`\varphi j` of {lean}`f`), and let $`a \in \mathcal{A}_d`, $`d > 0`. Then the pullback of sections
$`\Gamma(D_+(a), \mathcal{O}_{\operatorname{Proj} \mathcal{A}}(n)) \to \Gamma(D_+(f a), \mathcal{O}_{\operatorname{Proj} \mathcal{B}}(n))`
along {lean}`Proj.map f`, given as {lean}`ψ`, exhibits its target as the base change along
$`\Gamma(D_+(a), \mathcal{O}) \to \Gamma(D_+(f a), \mathcal{O})`. -/
theorem isBaseChange_comap_basicOpen (hbc : ∀ j, IsBaseChange S (φ j)) :
    IsBaseChange Γ(Proj ℬ, basicOpen ℬ (f a)) ψ := by
  rw [IsBaseChange.iff_liftBaseChange_bijective]
  refine ⟨(injective_iff_map_eq_zero _).2 fun z hz ↦ ?_, fun m' ↦ ?_⟩
  · obtain ⟨k, j, h, t, rfl⟩ := exists_eq_theta f hf φ hφ ha hd n halg
      (fun j ↦ (hbc j).liftBaseChange_bijective.2) z
    rw [liftBaseChange_theta f hf φ hφ ha n halg ψ hψ] at hz
    obtain ⟨N, hN⟩ := (const_eq_zero_iff (HomogeneousIdeal.mem_irrelevant_of_mem ℬ hd
      (Graded.map_mem f ha)) ..).1 hz
    have ht : (mulPow ha N j _ rfl).baseChange S t = 0 := by
      refine (hbc _).liftBaseChange_injective (Subtype.ext ?_)
      rw [coe_liftBaseChange_mulPow f φ hφ ha, map_zero, Submodule.coe_zero]
      simpa only [map_pow] using hN
    have hJ : ((N * d + j : ℕ) : ℤ) = ((k + N) * d : ℕ) + n := by push_cast at h ⊢; linarith
    rw [← theta_mulPow f hf φ hφ ha n halg k j N _ _ h rfl rfl hJ, ht, map_zero]
  · obtain ⟨k, j, h, r, hr, rfl⟩ := exists_eq_const_basicOpen (Graded.map_mem f ha) hd m'
    obtain ⟨t, ht⟩ := (hbc j).liftBaseChange_bijective.2 ⟨r, hr⟩
    refine ⟨theta f hf φ hφ ha n halg k j h t, ?_⟩
    rw [liftBaseChange_theta f hf φ hφ ha n halg ψ hψ]
    exact const_ext (by rw [ht])

end AlgebraicGeometry.Proj.twistingSheaf

namespace AlgebraicGeometry.Proj

universe u

variable {R S : Type*} {A B : Type u} [CommRing R] [CommRing S] [Algebra R S]
  [CommRing A] [Algebra R A] [CommRing B] [Algebra R B] [Algebra S B] [IsScalarTower R S B]
  {𝒜 : ℕ → Submodule R A} [GradedAlgebra 𝒜] {ℬ : ℕ → Submodule S B} [GradedAlgebra ℬ]
  (f : 𝒜 →+*ᵍ ℬ) (hf : HomogeneousIdeal.irrelevant ℬ ≤ (HomogeneousIdeal.irrelevant 𝒜).map f)

/-- Over the preimage $`D_+(f a)` of a standard open $`D_+(a)`, {lean}`a` homogeneous of positive
degree, the comparison of twisting sheaves along a degreewise base change is bijective on sections:
both $`\Gamma(D_+(f a), \operatorname{Proj.map}(f)^{*} \mathcal{O}(n))` and
$`\Gamma(D_+(f a), \mathcal{O}(n))` are base changes of $`\Gamma(D_+(a), \mathcal{O}(n))`. -/
private theorem bijective_pullbackTwistingSheafMap_app_basicOpen_of_isBaseChange
    (φ : ∀ j, 𝒜 j →ₗ[R] ℬ j) (hφ : ∀ j x, (φ j x : B) = f x) (hbc : ∀ j, IsBaseChange S (φ j))
    {a : A} {d : ℕ} (ha : a ∈ 𝒜 d) (hd : 0 < d) (n : ℤ) :
    Function.Bijective ((pullbackTwistingSheafMap f hf n).app (map f hf ⁻¹ᵁ basicOpen 𝒜 a)) := by
  -- both modules over `D₊(f a)` are modules over `Γ(D₊(a), 𝒪)` through `Proj.map f`
  let := ((map f hf).appLE (basicOpen 𝒜 a) (basicOpen ℬ (f a))
    (map_preimage_basicOpen f hf a).ge).hom.toAlgebra
  let := Module.compHom Γ(twistingSheaf ℬ n, basicOpen ℬ (f a))
    (algebraMap Γ(Proj 𝒜, basicOpen 𝒜 a) Γ(Proj ℬ, basicOpen ℬ (f a)))
  have : IsScalarTower Γ(Proj 𝒜, basicOpen 𝒜 a) Γ(Proj ℬ, basicOpen ℬ (f a))
      Γ(twistingSheaf ℬ n, basicOpen ℬ (f a)) := .of_algebraMap_smul fun _ _ ↦ rfl
  let := Module.compHom Γ((Scheme.Modules.pullback (map f hf)).obj (twistingSheaf 𝒜 n),
      basicOpen ℬ (f a))
    (algebraMap Γ(Proj 𝒜, basicOpen 𝒜 a) Γ(Proj ℬ, basicOpen ℬ (f a)))
  have : IsScalarTower Γ(Proj 𝒜, basicOpen 𝒜 a) Γ(Proj ℬ, basicOpen ℬ (f a))
      Γ((Scheme.Modules.pullback (map f hf)).obj (twistingSheaf 𝒜 n), basicOpen ℬ (f a)) :=
    .of_algebraMap_smul fun _ _ ↦ rfl
  let ψ : Γ(twistingSheaf 𝒜 n, basicOpen 𝒜 a) →ₗ[Γ(Proj 𝒜, basicOpen 𝒜 a)]
      Γ(twistingSheaf ℬ n, basicOpen ℬ (f a)) :=
    { toFun := twistingSheaf.comap f hf (fun _ hy ↦ (map_preimage_basicOpen f hf a).ge hy)
      map_add' := map_add _
      map_smul' := twistingSheaf.comap_smul f hf _ }
  let χ : Γ(twistingSheaf 𝒜 n, basicOpen 𝒜 a) →ₗ[Γ(Proj 𝒜, basicOpen 𝒜 a)]
      Γ((Scheme.Modules.pullback (map f hf)).obj (twistingSheaf 𝒜 n), basicOpen ℬ (f a)) :=
    { toFun := (map f hf).pullbackSectionsLE _ _ _ (map_preimage_basicOpen f hf a).ge
      map_add' := map_add _
      map_smul' r s := ((map f hf).pullbackSectionsLE _ _ _ _).map_smulₛₗ r s }
  have hψ := twistingSheaf.isBaseChange_comap_basicOpen f hf φ hφ ha hd n (fun _ ↦ rfl) ψ
    (fun _ ↦ rfl) hbc
  have hχ := (map f hf).isBaseChange_pullbackSectionsLE (twistingSheaf 𝒜 n)
    (isAffineOpen_basicOpen 𝒜 a ha hd) (isAffineOpen_basicOpen ℬ (f a) (Graded.map_mem f ha) hd)
    (map_preimage_basicOpen f hf a).ge (fun _ ↦ rfl) χ (fun _ ↦ rfl)
  -- the comparison sends the pullback of a section `s` to `f(s)`
  rw [← Scheme.Modules.Hom.coe_appₗ]
  exact (hχ.bijective_iff_of_comp_eq
    ((pullbackTwistingSheafMap f hf n).appₗ (basicOpen ℬ (f a))) fun s ↦
      (Scheme.Modules.Hom.appₗ_apply _ _ _).trans <|
        (congrArg ((pullbackTwistingSheafMap f hf n).app _)
          ((map f hf).pullbackSectionsLE_self _ _ s)).trans
        (pullbackTwistingSheafMap_app_pullbackSections f hf n _ s)).mpr hψ

/-- *Twisting sheaves pull back to twisting sheaves along a base change.* If a graded ring
homomorphism {lean}`f : 𝒜 →+*ᵍ ℬ` over the coefficient extension $`R \to S` exhibits {lean}`B` as
the base change $`S \otimes_{R} A`, then the comparison
$`\operatorname{Proj.map}(f)^{*} \mathcal{O}_{\operatorname{Proj} \mathcal{A}}(n) \to
\mathcal{O}_{\operatorname{Proj} \mathcal{B}}(n)` is an isomorphism for every $`n : \mathbb{Z}`. No
element of degree one is needed. -/
@[stacks 01N2]
theorem isIso_pullbackTwistingSheafMap_of_isBaseChange
    (hfR : ∀ r : R, f (algebraMap R A r) = algebraMap R B r)
    (hbc : IsBaseChange S ({ toRingHom := f.toRingHom, commutes' := hfR } : A →ₐ[R] B).toLinearMap)
    (n : ℤ) : IsIso (pullbackTwistingSheafMap f hf n) := by
  -- the restrictions of `f` to the graded pieces
  let φ (j : ℕ) : 𝒜 j →ₗ[R] ℬ j :=
    { toFun x := ⟨f (x : A), Graded.map_mem f x.property⟩
      map_add' x y := Subtype.ext (map_add f (x : A) y)
      map_smul' r x := Subtype.ext (by simp [Algebra.smul_def, hfR]) }
  have hcover : ⨆ i : Σ d : ℕ+, 𝒜 d, basicOpen 𝒜 (i.2 : A) = ⊤ :=
    top_unique fun x _ ↦ TopologicalSpace.Opens.mem_iSup.mpr ⟨(affineOpenCover 𝒜).idx x, by
      have h : x ∈ (awayι 𝒜 _ _ _).opensRange := (affineOpenCover 𝒜).covers x
      exact (opensRange_awayι 𝒜 _ _ _).le h⟩
  refine (pullbackTwistingSheafMap f hf n).isIso_of_bijective_app
    (U := fun i : Σ d : ℕ+, 𝒜 d ↦ map f hf ⁻¹ᵁ basicOpen 𝒜 (i.2 : A))
    (fun i ↦ isAffineOpen_basicOpen ℬ (f i.2) (Graded.map_mem f i.2.property) i.1.pos)
    (by rw [← Scheme.Hom.preimage_iSup, hcover, Scheme.Hom.preimage_top])
    fun i ↦ bijective_pullbackTwistingSheafMap_app_basicOpen_of_isBaseChange f hf φ
      (fun _ _ ↦ rfl) (fun _ ↦ TauCeti.GradedAlgebra.isBaseChange_component hbc _ fun _ ↦ rfl)
      i.2.property i.1.pos n

end AlgebraicGeometry.Proj
