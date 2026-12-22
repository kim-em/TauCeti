/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.DividedPower
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight
public import TauCeti.Algebra.AlgebraicGroup.Hopf.Map
import scripts.DocRoles

set_option doc.verso true

/-!
# The divided-power operators of a homomorphism from the additive group shift weights

Let $`G` be an affine monoid scheme over $`R` with coordinate bialgebra $`H`, and let
$`x : \mathbb{G}_a \to G` be a homomorphism, given by a morphism
$`H \to R[s] = \operatorname{SymmetricAlgebra}(R, R)`. Restricting a representation $`V` of $`G`
along $`x` gives a representation of $`\mathbb{G}_a`, hence a locally finite divided-power family of
operators on $`V` ({name}`TauCeti.AdditiveGroup.comoduleEquivDividedPowerFamily`). These are the
operators {name}`TauCeti.AdditiveGroup.dividedPower` applied to $`V`, $`x` and $`n`: the point
$`x(a)` acts on $`V` by $`\sum_n a^n E^{(n)}`, so $`E^{(n)} = \operatorname{dividedPower}(V, x, n)`
is the coefficient of $`a^n` in the action of $`x(a)`
({name}`TauCeti.AdditiveGroup.endOfPoint_comp_tmul_eq_finsum`).

Let moreover $`D(X) \to G` be a homomorphism from the diagonalizable monoid scheme with character
monoid $`X`, given by $`\pi : H \to R[X]`, so that $`V` is the direct sum of its weight submodules
$`V_{\chi}` = {name}`TauCeti.DiagonalizableGroup.weightSpace` applied to $`V`, $`\pi` and $`\chi`.
Suppose that $`D(X)` normalizes $`x` through a character $`\alpha : X`, in the sense that

$`t \cdot x(a) = x(\alpha(t) a) \cdot t`

for all points $`t` of $`D(X)` and $`a` of $`\mathbb{G}_a` with values in a commutative $`R`-algebra
({forward}`BialgHom.HasConjugationWeight`; when $`X` is a group this reads
$`t x(a) t^{-1} = x(\alpha(t) a)`). Then the divided-power operators shift weights by multiples of
$`\alpha`:

$`E^{(n)} V_{\chi} \subseteq V_{\chi \alpha^n}`

({forward}`BialgHom.HasConjugationWeight.dividedPower_mem_weightSpace`). For a root subgroup
$`x_{\alpha}` of a split reductive group and its split maximal torus these are the operators
$`E_{\alpha}^{(n)}` and the inclusions
$`E_{\alpha}^{(n)} V_{\lambda} \subseteq V_{\lambda + n\alpha}` of the highest weight theory.

The weight shift is a consequence of a commutation relation between distributions. A linear
functional $`\varphi` on $`R[X]` and the $`n`-th coefficient functional $`\gamma_n` on $`R[s]` pull
back to elements of the convolution algebra of $`H`, which acts on every representation of $`G`, and
normalization through $`\alpha` gives

$`\varphi \cdot \gamma_n = \gamma_n \cdot (\alpha^n \cdot \varphi)`,

where $`\alpha^n \cdot \varphi` is $`\varphi` precomposed with multiplication by $`\alpha^n`
({forward}`BialgHom.HasConjugationWeight.convPrecomp_mul_convPrecomp_coeff`). Applied to the
functional picking out the coefficient of a character, this says how the weight projections move
past $`E^{(n)}`.

## Main definitions

* {forward}`BialgHom.HasConjugationWeight`: a homomorphism $`\mathbb{G}_a \to G` is normalized by a
  homomorphism $`D(X) \to G` through the character $`\alpha`.

## Main results

* {forward}`BialgHom.HasConjugationWeight.mapDomain_mul_mapDomain` and
  {forward}`BialgHom.hasConjugationWeight_iff_forall`: normalization through $`\alpha` holds for the
  points with values in every commutative algebra, and can be checked on them.
* {forward}`BialgHom.HasConjugationWeight.convPrecomp_mul_convPrecomp_coeff`: the commutation
  relation $`\varphi \cdot \gamma_n = \gamma_n \cdot (\alpha^n \cdot \varphi)` in the convolution
  algebra.
* {forward}`BialgHom.HasConjugationWeight.dividedPower_mem_weightSpace`: *the operator $`E^{(n)}`
  maps the $`\chi`-weight submodule into the $`\chi \alpha^n`-weight submodule.*

## References

* J. C. Jantzen, _Representations of Algebraic Groups_, 2nd ed. (2003), I.7.11 and I.7.14–I.7.18
  (the action of distributions on a representation and the adjoint action on distributions), II.1.2
  (root homomorphisms, $`t x_{\alpha}(a) t^{-1} = x_{\alpha}(\alpha(t) a)`) and II.1.19 (the weight
  shift $`X_{\alpha,n} M_{\lambda} \subseteq M_{\lambda + n\alpha}`).
-/

public section

open SymmetricAlgebra WithConv
open scoped TensorProduct

namespace BialgHom

open TauCeti TauCeti.AdditiveGroup

universe u v w

variable {R : Type u} [CommSemiring R] {H : Type v} [Semiring H] [Bialgebra R H]
variable {X : Type w} [CommMonoid X]

/-- *A homomorphism from the additive group normalized by a diagonalizable monoid scheme
through a character.* Let $`x : H \to R[s]` and $`\pi : H \to R[X]` be the coordinate morphisms of
homomorphisms $`\mathbb{G}_a \to G` and $`D(X) \to G`, and let $`\alpha : X`. The condition is that

$`t \cdot x(a) = x(\alpha(t) a) \cdot t`

for all points $`t` of $`D(X)` and $`a` of $`\mathbb{G}_a` with values in a commutative
{lean}`R`-algebra ({forward}`BialgHom.HasConjugationWeight.mapDomain_mul_mapDomain`); when {lean}`X`
is a group this says that conjugation by $`t` multiplies the parameter of {lean}`x` by $`\alpha(t)`.
It is stated for the universal points, with values in $`R[X] \otimes R[s]`, which is equivalent
({forward}`BialgHom.hasConjugationWeight_iff_forall`). -/
def HasConjugationWeight (x : H →ₐc[R] SymmetricAlgebra R R) (π : H →ₐc[R] MonoidAlgebra R X)
    (α : X) : Prop :=
  π.mapDomain (toConv (Algebra.TensorProduct.includeLeft :
        MonoidAlgebra R X →ₐ[R] MonoidAlgebra R X ⊗[R] SymmetricAlgebra R R)) *
      x.mapDomain (toConv Algebra.TensorProduct.includeRight) =
    x.mapDomain (gaPointsMulEquiv.symm
        (Multiplicative.ofAdd (MonoidAlgebra.single α (1 : R) ⊗ₜ[R] ι R R 1))) *
      π.mapDomain (toConv Algebra.TensorProduct.includeLeft)

variable {x : H →ₐc[R] SymmetricAlgebra R R} {π : H →ₐc[R] MonoidAlgebra R X} {α : X}

/-- Normalization through {lean}`α` is the relation $`t \cdot x(a) = x(\alpha(t) a) \cdot t` for the
universal points $`t` of $`D(X)` and $`a` of $`\mathbb{G}_a`, with values in $`R[X] \otimes R[s]`.
-/
theorem hasConjugationWeight_iff :
    x.HasConjugationWeight π α ↔
      π.mapDomain (toConv (Algebra.TensorProduct.includeLeft :
            MonoidAlgebra R X →ₐ[R] MonoidAlgebra R X ⊗[R] SymmetricAlgebra R R)) *
          x.mapDomain (toConv Algebra.TensorProduct.includeRight) =
        x.mapDomain (gaPointsMulEquiv.symm
            (Multiplicative.ofAdd (MonoidAlgebra.single α (1 : R) ⊗ₜ[R] ι R R 1))) *
          π.mapDomain (toConv Algebra.TensorProduct.includeLeft) :=
  Iff.rfl

/-- *Normalization through a character, on points.* If $`D(X)` normalizes $`x : \mathbb{G}_a \to G`
through {lean}`α`, then $`t \cdot x(a) = x(\alpha(t) a) \cdot t` for every point {lean}`t` of
$`D(X)` and every {lean}`a` in a commutative {lean}`R`-algebra. -/
theorem HasConjugationWeight.mapDomain_mul_mapDomain (h : x.HasConjugationWeight π α)
    {A : Type*} [CommSemiring A] [Algebra R A] (t : WithConv (MonoidAlgebra R X →ₐ[R] A))
    (a : A) :
    π.mapDomain t * x.mapDomain (gaPointsMulEquiv.symm (Multiplicative.ofAdd a)) =
      x.mapDomain (gaPointsMulEquiv.symm
          (Multiplicative.ofAdd (t.ofConv (MonoidAlgebra.single α 1) * a))) *
        π.mapDomain t := by
  -- Specialize the universal points along the algebra map `R[X] ⊗ R[s] → A` given by `t`, `a`.
  set c : WithConv (SymmetricAlgebra R R →ₐ[R] A) :=
    gaPointsMulEquiv.symm (Multiplicative.ofAdd a) with hc
  set φ : MonoidAlgebra R X ⊗[R] SymmetricAlgebra R R →ₐ[R] A :=
    Algebra.TensorProduct.productMap t.ofConv c.ofConv with hφ
  have hl : _root_.AlgHom.mapValue φ (toConv Algebra.TensorProduct.includeLeft) = t := by
    rw [_root_.AlgHom.mapValue_apply, ofConv_toConv, hφ,
      Algebra.TensorProduct.productMap_left, toConv_ofConv]
  have hr : _root_.AlgHom.mapValue φ (toConv Algebra.TensorProduct.includeRight) = c := by
    rw [_root_.AlgHom.mapValue_apply, ofConv_toConv, hφ,
      Algebra.TensorProduct.productMap_right, toConv_ofConv]
  have hs : _root_.AlgHom.mapValue φ (gaPointsMulEquiv.symm
        (Multiplicative.ofAdd (MonoidAlgebra.single α (1 : R) ⊗ₜ[R] ι R R 1))) =
      (gaPointsMulEquiv (R := R)).symm
        (Multiplicative.ofAdd (t.ofConv (MonoidAlgebra.single α 1) * a)) := by
    rw [mapValue_gaPointsMulEquiv_symm_apply, toAdd_ofAdd, hφ,
      Algebra.TensorProduct.productMap_apply_tmul, hc, gaPointsMulEquiv_symm_apply_ι,
      toAdd_ofAdd]
  have key := congrArg (_root_.AlgHom.mapValue φ) (hasConjugationWeight_iff.mp h)
  rwa [map_mul, map_mul, ← mapDomain_mapValue_apply, ← mapDomain_mapValue_apply,
    ← mapDomain_mapValue_apply, hl, hr, hs] at key

/-- *Normalization through a character can be checked on points.* The homomorphism
$`x : \mathbb{G}_a \to G` is normalized by $`D(X)` through {lean}`α` exactly when
$`t \cdot x(a) = x(\alpha(t) a) \cdot t` for every point $`t` of $`D(X)` and every $`a` in a
commutative {lean}`R`-algebra. -/
theorem hasConjugationWeight_iff_forall :
    x.HasConjugationWeight π α ↔
      ∀ (A : Type (max u w)) [CommSemiring A] [Algebra R A]
        (t : WithConv (MonoidAlgebra R X →ₐ[R] A)) (a : A),
        π.mapDomain t * x.mapDomain (gaPointsMulEquiv.symm (Multiplicative.ofAdd a)) =
          x.mapDomain (gaPointsMulEquiv.symm
              (Multiplicative.ofAdd (t.ofConv (MonoidAlgebra.single α 1) * a))) *
            π.mapDomain t := by
  refine ⟨fun h A _ _ t a ↦ h.mapDomain_mul_mapDomain t a, fun h ↦ ?_⟩
  have hr : (gaPointsMulEquiv.symm (Multiplicative.ofAdd
        ((1 : MonoidAlgebra R X) ⊗ₜ[R] ι R R 1)) :
      WithConv (SymmetricAlgebra R R →ₐ[R] MonoidAlgebra R X ⊗[R] SymmetricAlgebra R R)) =
      toConv Algebra.TensorProduct.includeRight := by
    rw [MulEquiv.symm_apply_eq, ← ofAdd_toAdd (gaPointsMulEquiv _), toAdd_gaPointsMulEquiv,
      ofConv_toConv, Algebra.TensorProduct.includeRight_apply]
  have key := h _ (toConv Algebra.TensorProduct.includeLeft)
    ((1 : MonoidAlgebra R X) ⊗ₜ[R] ι R R 1)
  rwa [hr, ofConv_toConv, Algebra.TensorProduct.includeLeft_apply,
    Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul] at key

/-- Normalization through a character is preserved by a homomorphism $`G \to G'`: if $`D(X)`
normalizes $`x : \mathbb{G}_a \to G` through {lean}`α`, then it normalizes the composite
$`\mathbb{G}_a \to G \to G'` through {lean}`α`. Here {lean}`f` is the coordinate morphism of
$`G \to G'`. -/
theorem HasConjugationWeight.comp {H' : Type*} [Semiring H'] [Bialgebra R H']
    (h : x.HasConjugationWeight π α) (f : H' →ₐc[R] H) :
    (x.comp f).HasConjugationWeight (π.comp f) α := by
  rw [hasConjugationWeight_iff, mapDomain_comp, mapDomain_comp, MonoidHom.comp_apply,
    MonoidHom.comp_apply, MonoidHom.comp_apply, ← map_mul, ← map_mul,
    hasConjugationWeight_iff.mp h]

section Distribution

/-- The pairing of $`R[X] \otimes R[s]` with a functional {lean}`φ` on $`R[X]` and the {lean}`n`-th
coefficient functional on $`R[s]`, evaluated on the product of a universal point of $`\mathbb{G}_a`
rescaled by {lean}`α` and an element of $`R[X]`. -/
private theorem mul'_map_coeff_scaledPoint_mul (φ : MonoidAlgebra R X →ₗ[R] R) (α : X) (n : ℕ)
    (m : MonoidAlgebra R X) (p : SymmetricAlgebra R R) :
    LinearMap.mul' R R (TensorProduct.map φ (coeff R n)
        (((gaPointsMulEquiv (R := R)).symm (Multiplicative.ofAdd
            (MonoidAlgebra.single α (1 : R) ⊗ₜ[R] ι R R 1))).ofConv p * m ⊗ₜ[R] 1)) =
      coeff R n p * φ (MonoidAlgebra.single (α ^ n) 1 * m) := by
  set τ : SymmetricAlgebra R R →ₐ[R] MonoidAlgebra R X ⊗[R] SymmetricAlgebra R R :=
    (gaPointsMulEquiv.symm (Multiplicative.ofAdd
      (MonoidAlgebra.single α (1 : R) ⊗ₜ[R] ι R R 1))).ofConv with hτ
  -- Both sides are linear in `p`: compare them on the monomials `sᵏ`.
  refine DFunLike.congr_fun (f := LinearMap.mul' R R ∘ₗ TensorProduct.map φ (coeff R n) ∘ₗ
      LinearMap.mulRight R (m ⊗ₜ[R] (1 : SymmetricAlgebra R R)) ∘ₗ τ.toLinearMap)
    (g := φ (MonoidAlgebra.single (α ^ n) 1 * m) • coeff R n)
    ((monomialBasis R).ext fun k ↦ ?_) p |>.trans (mul_comm _ _)
  have hk : τ (ι R R 1 ^ k) = MonoidAlgebra.single (α ^ k) (1 : R) ⊗ₜ[R] (ι R R 1 ^ k) := by
    rw [map_pow, hτ, gaPointsMulEquiv_symm_apply_ι, toAdd_ofAdd,
      Algebra.TensorProduct.tmul_pow, MonoidAlgebra.single_pow, one_pow]
  -- On `sᵏ` both sides are `φ (αᵏ m)` when `k = n`, and vanish otherwise.
  rw [monomialBasis_apply]
  obtain rfl | hkn := eq_or_ne k n
  · simp [hk, coeff_pow]
  · simp [hk, coeff_pow, hkn]

/-- *Distributions of the additive group and of a diagonalizable monoid scheme commute up to a twist
by the weight.* Let $`D(X)` normalize $`x : \mathbb{G}_a \to G` through {lean}`α`, let {lean}`φ` be
a linear functional on $`R[X]`, and let $`\gamma_n` be the {lean}`n`-th coefficient functional on
$`R[s]`. In the convolution algebra of the coordinate bialgebra of $`G`, the pullbacks satisfy
$`\varphi \cdot \gamma_n = \gamma_n \cdot (\alpha^n \cdot \varphi)`, where $`\alpha^n \cdot \varphi`
is {lean}`φ` precomposed with multiplication by $`\alpha^n`. -/
theorem HasConjugationWeight.convPrecomp_mul_convPrecomp_coeff (h : x.HasConjugationWeight π α)
    (φ : MonoidAlgebra R X →ₗ[R] R) (n : ℕ) :
    π.toCoalgHom.convPrecomp (toConv φ) * x.toCoalgHom.convPrecomp (toConv (coeff R n)) =
      x.toCoalgHom.convPrecomp (toConv (coeff R n)) *
        π.toCoalgHom.convPrecomp
          (toConv (φ ∘ₗ LinearMap.mulLeft R (MonoidAlgebra.single (α ^ n) (1 : R)))) := by
  -- The underlying linear map of a convolution product of two points.
  have hmul (g₁ g₂ : WithConv (H →ₐ[R] MonoidAlgebra R X ⊗[R] SymmetricAlgebra R R)) :
      (g₁ * g₂).ofConv.toLinearMap =
        LinearMap.mul' R _ ∘ₗ
          TensorProduct.map g₁.ofConv.toLinearMap g₂.ofConv.toLinearMap ∘ₗ Coalgebra.comul := by
    have hb := _root_.AlgHom.toLinearMap_convMul g₁ g₂
    rw [LinearMap.convMul_def] at hb
    exact toConv_injective hb
  -- Pair both sides of the relation between the universal points with `φ ⊗ γₙ`.
  have key := congrArg (fun g : WithConv (H →ₐ[R] MonoidAlgebra R X ⊗[R] SymmetricAlgebra R R) ↦
    LinearMap.mul' R R ∘ₗ TensorProduct.map φ (coeff R n) ∘ₗ g.ofConv.toLinearMap)
    (hasConjugationWeight_iff.mp h)
  simp only [hmul] at key
  have hl : LinearMap.mul' R R ∘ₗ TensorProduct.map φ (coeff R n) ∘ₗ
        LinearMap.mul' R (MonoidAlgebra R X ⊗[R] SymmetricAlgebra R R) ∘ₗ
        TensorProduct.map
          (π.mapDomain (toConv (Algebra.TensorProduct.includeLeft : MonoidAlgebra R X →ₐ[R]
            MonoidAlgebra R X ⊗[R] SymmetricAlgebra R R))).ofConv.toLinearMap
          (x.mapDomain (toConv Algebra.TensorProduct.includeRight)).ofConv.toLinearMap =
      LinearMap.mul' R R ∘ₗ TensorProduct.map (π.toCoalgHom.convPrecomp (toConv φ)).ofConv
        (x.toCoalgHom.convPrecomp (toConv (coeff R n))).ofConv :=
    TensorProduct.ext' fun a b ↦ by simp
  have hr : LinearMap.mul' R R ∘ₗ TensorProduct.map φ (coeff R n) ∘ₗ
        LinearMap.mul' R (MonoidAlgebra R X ⊗[R] SymmetricAlgebra R R) ∘ₗ
        TensorProduct.map
          (x.mapDomain (gaPointsMulEquiv.symm (Multiplicative.ofAdd
            (MonoidAlgebra.single α (1 : R) ⊗ₜ[R] ι R R 1)))).ofConv.toLinearMap
          (π.mapDomain (toConv (Algebra.TensorProduct.includeLeft : MonoidAlgebra R X →ₐ[R]
            MonoidAlgebra R X ⊗[R] SymmetricAlgebra R R))).ofConv.toLinearMap =
      LinearMap.mul' R R ∘ₗ
        TensorProduct.map (x.toCoalgHom.convPrecomp (toConv (coeff R n))).ofConv
          (π.toCoalgHom.convPrecomp (toConv
            (φ ∘ₗ LinearMap.mulLeft R (MonoidAlgebra.single (α ^ n) (1 : R))))).ofConv :=
    TensorProduct.ext' fun a b ↦ by
      -- Evaluating both sides at `a ⊗ b` leaves the pairing of `φ ⊗ γₙ` with the product of
      -- the rescaled universal point at `x a` and `π b ⊗ 1` on the left, and
      -- `γₙ (x a) * φ (αⁿ * π b)` on the right.
      simp only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.mul'_apply,
        AlgHom.toLinearMap_apply, mapDomain_apply, ofConv_toConv, AlgHom.comp_apply,
        Algebra.TensorProduct.includeLeft_apply, CoalgHom.convPrecomp_apply_ofConv,
        LinearMap.coe_ofClass, coe_toCoalgHom, LinearMap.mulLeft_apply]
      exact mul'_map_coeff_scaledPoint_mul φ α n (π b) (x a)
  refine WithConv.ofConv_injective ?_
  rw [LinearMap.convMul_def, LinearMap.convMul_def, ofConv_toConv, ofConv_toConv,
    ← LinearMap.comp_assoc, ← LinearMap.comp_assoc, ← hl, ← hr]
  simpa only [LinearMap.comp_assoc] using key

end Distribution

section WeightShift

variable {V : Type*} [AddCommMonoid V] [Module R V] [Comodule R H V]

/-- *The divided-power operators of a homomorphism from the additive group shift weights.* If
$`D(X)` normalizes $`x : \mathbb{G}_a \to G` through {lean}`α`, then on every representation of $`G`
the operator $`E^{(n)}` maps the {lean}`χ`-weight submodule into the $`\chi \alpha^n`-weight
submodule. -/
theorem HasConjugationWeight.dividedPower_mem_weightSpace (h : x.HasConjugationWeight π α)
    (n : ℕ) {χ : X} {v : V} (hv : v ∈ DiagonalizableGroup.weightSpace V π.toCoalgHom χ) :
    dividedPower V x.toCoalgHom n v ∈
      DiagonalizableGroup.weightSpace V π.toCoalgHom (χ * α ^ n) := by
  -- The projection onto the weight `χ αⁿ` fixes `E⁽ⁿ⁾ v`: move it past `E⁽ⁿ⁾`.
  have key : Comodule.convolutionAction (M := V)
        (π.toCoalgHom.convPrecomp (toConv (Comodule.monoidCoeff R X (χ * α ^ n))))
        (dividedPower V x.toCoalgHom n v) = dividedPower V x.toCoalgHom n v := by
    -- The functional `αⁿ · γ`, for `γ` the coefficient of `χ αⁿ`, takes the value `1` at `χ`.
    have hχ : (Comodule.monoidCoeff R X (χ * α ^ n) ∘ₗ
        LinearMap.mulLeft R (MonoidAlgebra.single (α ^ n) (1 : R))) (MonoidAlgebra.single χ 1) =
        1 := by
      simp [MonoidAlgebra.single_mul_single, mul_comm]
    rw [dividedPower_eq_convolutionAction, ← mul_apply_eq_comp, ← map_mul,
      h.convPrecomp_mul_convPrecomp_coeff, map_mul, mul_apply_eq_comp,
      DiagonalizableGroup.convolutionAction_convPrecomp_of_mem_weightSpace hv, hχ, one_smul]
  rw [← key]
  exact DiagonalizableGroup.convolutionAction_convPrecomp_monoidCoeff_mem_weightSpace _ _ _

/-- The divided-power operator $`E^{(n)}` of a homomorphism from the additive group normalized
through {lean}`α` maps the {lean}`χ`-weight submodule into the $`\chi \alpha^n`-weight submodule. -/
theorem HasConjugationWeight.map_dividedPower_weightSpace_le (h : x.HasConjugationWeight π α)
    (n : ℕ) (χ : X) :
    (DiagonalizableGroup.weightSpace V π.toCoalgHom χ).map (dividedPower V x.toCoalgHom n) ≤
      DiagonalizableGroup.weightSpace V π.toCoalgHom (χ * α ^ n) :=
  Submodule.map_le_iff_le_comap.mpr fun _ hv ↦ h.dividedPower_mem_weightSpace n hv

end WeightShift

end BialgHom
