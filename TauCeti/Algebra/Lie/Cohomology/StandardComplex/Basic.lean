/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.LinearAlgebra.ExteriorPower.Basic
public import TauCeti.Algebra.Lie.Cohomology.ChevalleyEilenberg
public import TauCeti.Algebra.Lie.UniversalEnveloping.Bialgebra
public import TauCeti.Algebra.Lie.UniversalEnveloping.Module
import TauCeti.Algebra.Lie.UniversalEnveloping.Augmentation.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The standard complex of a Lie algebra

Let $`L` be a Lie algebra over a commutative ring $`R` and $`U = U(L)` its universal enveloping
algebra. The standard complex of $`L` is the chain complex of left $`U`-modules
$`\cdots \to U \otimes \bigwedge^2 L \to U \otimes L \to U`, with $`U \otimes \bigwedge^k L` in
degree $`k` and the differential
$`d(u \otimes x_0 \land \cdots \land x_k) = \sum_i (-1)^i u x_i \otimes x_0 \land \cdots \hat{x}_i \cdots \land x_k`
$`+ \sum_{i < j} (-1)^{i + j} u \otimes [x_i, x_j] \land x_0 \land \cdots \hat{x}_i \cdots \hat{x}_j \cdots \land x_k`.
When $`L` is free over $`R`, the complex augmented by the counit
$`U \otimes \bigwedge^0 L = U \to R` is a free resolution of the trivial module $`R`, the standard
(Chevalley–Eilenberg, or Koszul) resolution. This file constructs the complex and its augmentation
and proves exactness in degree zero, which holds for every $`L`: the image of $`U \otimes L \to U`
is the augmentation ideal. Exactness in positive degrees rests on the Poincaré–Birkhoff–Witt
theorem; for $`L` free of finite rank it is proved in
{module -checked}`TauCeti.Algebra.Lie.Cohomology.StandardComplex.Exact`, through the reformulation
{forward}`TauCeti.LieAlgebra.standardComplex_exactAt_succ_iff` in terms of the differentials.

A $`U`-linear map out of $`U \otimes \bigwedge^k L` is determined by its values on the generators
$`1 \otimes x_1 \land \cdots \land x_k` ({forward}`TauCeti.LieAlgebra.standardComplex.hom_ext`),
which form an alternating map: the $`U`-linear maps to a $`U`-module $`M` are the
Chevalley–Eilenberg $`k`-cochains of $`L` with coefficients in $`M`
({forward}`TauCeti.LieAlgebra.standardComplex.homEquiv`). The differential is defined through this
dictionary: it is the $`U`-linear map whose cochain is the Chevalley–Eilenberg differential of the
cochain of generators $`x_1, \ldots, x_k \mapsto 1 \otimes x_1 \land \cdots \land x_k`, for the
action of $`L` on $`U \otimes \bigwedge^k L` by left multiplication. By the naturality of the
Chevalley–Eilenberg differential, composing with the differential is then the Chevalley–Eilenberg
differential on cochains ({forward}`TauCeti.LieAlgebra.standardComplex.homEquiv_comp_d`), so
$`\operatorname{Hom}_U(-, M)` turns the standard complex into the Chevalley–Eilenberg complex of
$`M`, and $`d \circ d = 0` follows from {name}`TauCeti.LieModule.Cohomology.d_d`.

## Main definitions

* {forward}`TauCeti.LieAlgebra.standardComplex.homEquiv`: $`U`-linear maps
  $`U \otimes \bigwedge^k L \to M` are the $`k`-cochains of $`L` with values in $`M`.
* {forward}`TauCeti.LieAlgebra.standardComplex.d`: the differential
  $`U \otimes \bigwedge^{k+1} L \to U \otimes \bigwedge^k L`.
* {forward}`TauCeti.LieAlgebra.standardComplex`: the standard complex, a chain complex of
  $`U`-modules.
* {forward}`TauCeti.LieAlgebra.standardComplex.ε`: the augmentation
  $`U \otimes \bigwedge^0 L \to R`, semilinear over the counit $`U \to R`.

## Main results

* {forward}`TauCeti.LieAlgebra.standardComplex.homEquiv_comp_d`: under
  {forward (full := TauCeti.LieAlgebra.standardComplex.homEquiv)}`homEquiv`, composing with the
  differential is the Chevalley–Eilenberg differential.
* {forward}`TauCeti.LieAlgebra.standardComplex.d_comp_d`: the differential squares to zero.
* {forward}`TauCeti.LieAlgebra.standardComplex.d_zero_tmul_ιMulti`,
  {forward}`TauCeti.LieAlgebra.standardComplex.d_succ_tmul_ιMulti`: the formula for the
  differential, and {forward}`TauCeti.LieAlgebra.standardComplex.d_one_tmul_ιMulti`:
  $`d(u \otimes x \land y) = u x \otimes y - u y \otimes x - u \otimes [x, y]`.
* {forward}`TauCeti.LieAlgebra.standardComplex_exactAt_succ_iff`: the complex is exact in degree
  $`k + 1` exactly when the differentials into and out of that degree are exact.
* {forward}`TauCeti.LieAlgebra.standardComplex.exact_d_zero_ε`,
  {forward}`TauCeti.LieAlgebra.standardComplex.ε_surjective`: the augmented complex is exact in
  degree zero, that is, the image of $`U \otimes L \to U` is the augmentation ideal.

## References

* C. Chevalley and S. Eilenberg, _Cohomology theory of Lie groups and Lie algebras_,
  Trans. Amer. Math. Soc. 63 (1948), 85–124.
* H. Cartan and S. Eilenberg, _Homological Algebra_, Princeton University Press, 1956,
  Chapter XIII.
* C. A. Weibel, _An Introduction to Homological Algebra_, Cambridge University Press, 1994,
  §7.7.
-/

public section

open TensorProduct

namespace TauCeti.LieAlgebra

universe u v w

variable (R : Type u) (L : Type v) [CommRing R] [LieRing L] [LieAlgebra R L]

local notation "U" => _root_.UniversalEnvelopingAlgebra R L

namespace standardComplex

/-- The generators $`1 \otimes x_1 \land \cdots \land x_k` of the degree {lean}`k` term
$`U(L) \otimes \bigwedge^k L` of the standard complex, as an alternating map. -/
noncomputable def ιMulti (k : ℕ) : L [⋀^Fin k]→ₗ[R] U ⊗[R] ⋀[R]^k L :=
  (TensorProduct.mk R U (⋀[R]^k L) 1).compAlternatingMap (exteriorPower.ιMulti R k)

variable {R L} in
/-- The generator of $`U(L) \otimes \bigwedge^k L` at $`x_1, \ldots, x_k` is
$`1 \otimes x_1 \land \cdots \land x_k`. -/
@[simp]
theorem ιMulti_apply (k : ℕ) (v : Fin k → L) :
    ιMulti R L k v = 1 ⊗ₜ exteriorPower.ιMulti R k v := by
  simp only [ιMulti, LinearMap.compAlternatingMap_apply, TensorProduct.mk_apply]

section HomEquiv

variable (M : Type w) [AddCommGroup M] [Module R M]
  [Module (_root_.UniversalEnvelopingAlgebra R L) M]
  [IsScalarTower R (_root_.UniversalEnvelopingAlgebra R L) M]

/-- *$`U(L)`-linear maps out of $`U(L) \otimes \bigwedge^k L` are the {lean}`k`-cochains.* A
$`U(L)`-linear map to {lean}`M` is determined by its values
$`f (1 \otimes x_1 \land \cdots \land x_k)` on the generators, and these can be prescribed by an
arbitrary alternating map. -/
noncomputable def homEquiv (k : ℕ) :
    (U ⊗[R] ⋀[R]^k L →ₗ[U] M) ≃ₗ[R] L [⋀^Fin k]→ₗ[R] M :=
  (AlgebraTensorModule.lift.equiv R U R U (⋀[R]^k L) M).symm ≪≫ₗ
    LinearMap.ringLmapEquivSelf U R (⋀[R]^k L →ₗ[R] M) ≪≫ₗ
    exteriorPower.alternatingMapLinearEquiv.symm

variable {R L M}

/-- The cochain of a $`U(L)`-linear map {lean}`f` is
$`x_1, \ldots, x_k \mapsto f (1 \otimes x_1 \land \cdots \land x_k)`. -/
@[simp]
theorem homEquiv_apply {k : ℕ} (f : U ⊗[R] ⋀[R]^k L →ₗ[U] M) (v : Fin k → L) :
    homEquiv R L M k f v = f (1 ⊗ₜ exteriorPower.ιMulti R k v) := by
  simp [homEquiv, AlgebraTensorModule.lift.equiv]

/-- The $`U(L)`-linear map of a cochain {lean}`ω` sends $`u \otimes x_1 \land \cdots \land x_k` to
$`u \cdot \omega (x_1, \ldots, x_k)`. -/
@[simp]
theorem homEquiv_symm_apply_tmul {k : ℕ} (ω : L [⋀^Fin k]→ₗ[R] M) (u : U) (v : Fin k → L) :
    (homEquiv R L M k).symm ω (u ⊗ₜ exteriorPower.ιMulti R k v) = u • ω v := by
  simp [homEquiv, AlgebraTensorModule.lift.equiv]

/-- *$`U(L)`-linear maps out of $`U(L) \otimes \bigwedge^k L` are determined by their values on the
generators* $`1 \otimes x_1 \land \cdots \land x_k`. -/
@[ext high + 1]
theorem hom_ext {k : ℕ} {f g : U ⊗[R] ⋀[R]^k L →ₗ[U] M}
    (h : ∀ v, f (1 ⊗ₜ exteriorPower.ιMulti R k v) = g (1 ⊗ₜ exteriorPower.ιMulti R k v)) :
    f = g :=
  (homEquiv R L M k).injective <| AlternatingMap.ext fun v ↦ by
    rw [homEquiv_apply, homEquiv_apply, h]

/-- {name}`homEquiv` is natural in the target. -/
theorem homEquiv_comp {M' : Type*} [AddCommGroup M'] [Module R M'] [Module U M']
    [IsScalarTower R U M'] {k : ℕ} (g : M →ₗ[U] M') (f : U ⊗[R] ⋀[R]^k L →ₗ[U] M) :
    homEquiv R L M' k (g ∘ₗ f) =
      (g.restrictScalars R).compAlternatingMap (homEquiv R L M k f) := by
  ext v
  simp

end HomEquiv

/-- The differential $`U(L) \otimes \bigwedge^{k+1} L \to U(L) \otimes \bigwedge^k L` of the
standard complex: the $`U(L)`-linear map that corresponds under {name}`homEquiv` to the
Chevalley–Eilenberg differential of the cochain of generators {lean}`standardComplex.ιMulti R L k`,
for the action of {lean}`L` on $`U(L) \otimes \bigwedge^k L` by left multiplication. Its formula is
{forward}`d_zero_tmul_ιMulti` and {forward}`d_succ_tmul_ιMulti`.
-/
noncomputable def d (k : ℕ) : U ⊗[R] ⋀[R]^(k + 1) L →ₗ[U] U ⊗[R] ⋀[R]^k L :=
  letI := UniversalEnvelopingAlgebra.asLieRingModule R L (U ⊗[R] ⋀[R]^k L)
  haveI := UniversalEnvelopingAlgebra.asLieModule R L (U ⊗[R] ⋀[R]^k L)
  (homEquiv R L _ (k + 1)).symm (LieModule.Cohomology.d R L _ k (ιMulti R L k))

variable {R L}

/-- *$`\operatorname{Hom}_U(-, M)` turns the standard complex into the Chevalley–Eilenberg complex.*
For a $`U(L)`-module {lean}`M` whose {lean}`L`-module structure is the action of the canonical
generators, the cochain of $`f \circ d` is the Chevalley–Eilenberg differential of the cochain of
{lean}`f`. -/
theorem homEquiv_comp_d {M : Type w} [AddCommGroup M] [Module R M] [Module U M]
    [IsScalarTower R U M] [LieRingModule L M] [LieModule R L M]
    (hM : ∀ (x : L) (m : M), _root_.UniversalEnvelopingAlgebra.ι R x • m = ⁅x, m⁆) {k : ℕ}
    (f : U ⊗[R] ⋀[R]^k L →ₗ[U] M) :
    homEquiv R L M (k + 1) (f ∘ₗ d R L k) =
      LieModule.Cohomology.d R L M k (homEquiv R L M k f) := by
  let := UniversalEnvelopingAlgebra.asLieRingModule R L (U ⊗[R] ⋀[R]^k L)
  have := UniversalEnvelopingAlgebra.asLieModule R L (U ⊗[R] ⋀[R]^k L)
  -- `f` intertwines left multiplication by `ι x` on `U ⊗ ⋀ᵏ L` with the bracket on `M`, so the
  -- naturality of the Chevalley–Eilenberg differential applies to `f` and `ιMulti R L k`.
  have h := LieModule.Cohomology.compLinearMap_d_eq_compAlternatingMap_d (LieHom.id : L →ₗ⁅R⁆ L)
    (f := f.restrictScalars R) (ω := homEquiv R L M k f) (ω' := ιMulti R L k)
    (fun y m ↦ by
      simp only [LieHom.id_apply, LinearMap.coe_restrictScalars]
      rw [UniversalEnvelopingAlgebra.asLieRingModule_bracket, map_smul, hM])
    (by ext v; simp)
  rw [homEquiv_comp, d, LinearEquiv.apply_symm_apply]
  ext v
  simpa using congr($h v).symm

variable (R L) in
/-- *The differential of the standard complex squares to zero.* -/
@[simp]
theorem d_comp_d (k : ℕ) : d R L k ∘ₗ d R L (k + 1) = 0 := by
  let := UniversalEnvelopingAlgebra.asLieRingModule R L (U ⊗[R] ⋀[R]^k L)
  have := UniversalEnvelopingAlgebra.asLieModule R L (U ⊗[R] ⋀[R]^k L)
  apply (homEquiv R L _ (k + 2)).injective
  rw [homEquiv_comp_d fun x m ↦ (UniversalEnvelopingAlgebra.asLieRingModule_bracket R L _ x m).symm,
    d, LinearEquiv.apply_symm_apply, LieModule.Cohomology.d_d, map_zero]

/-- The action of {lean}`L` on $`U(L) \otimes \bigwedge^k L` by left multiplication, used to define
{name}`d`: $`[x, u \otimes y] = x u \otimes y`. -/
@[simp]
theorem lie_tmul {k : ℕ} (x : L) (u : U) (y : ⋀[R]^k L) :
    letI := UniversalEnvelopingAlgebra.asLieRingModule R L (U ⊗[R] ⋀[R]^k L)
    ⁅x, u ⊗ₜ[R] y⁆ = (_root_.UniversalEnvelopingAlgebra.ι R x * u) ⊗ₜ y := by
  rw [UniversalEnvelopingAlgebra.asLieRingModule_bracket, smul_tmul', smul_eq_mul]

/-- The differential $`U(L) \otimes L \to U(L) \otimes \bigwedge^0 L` in degree one:
$`d(u \otimes x) = u x \otimes 1`. -/
@[simp]
theorem d_zero_tmul_ιMulti (u : U) (v : Fin 1 → L) :
    d R L 0 (u ⊗ₜ exteriorPower.ιMulti R 1 v) =
      (u * _root_.UniversalEnvelopingAlgebra.ι R (v 0)) ⊗ₜ exteriorPower.ιMulti R 0 ![] := by
  simp [d, smul_tmul']

/-- *The formula for the differential of the standard complex* in positive degree:
$`d(u \otimes x_0 \land \cdots \land x_{k+1}) = \sum_i (-1)^i u x_i \otimes \cdots \hat{x}_i \cdots + \sum_{i < j} (-1)^{i + j} u \otimes [x_i, x_j] \land \cdots`,
where the pairs $`i < j` are written as {lean}`fun i j : Fin (k + 1) => (i.castSucc, j.succ)` with
$`i \le j`. -/
theorem d_succ_tmul_ιMulti {k : ℕ} (u : U) (v : Fin (k + 2) → L) :
    d R L (k + 1) (u ⊗ₜ exteriorPower.ιMulti R (k + 2) v) =
      ∑ i : Fin (k + 2), (-1 : ℤ) ^ (i : ℕ) •
          (u * _root_.UniversalEnvelopingAlgebra.ι R (v i)) ⊗ₜ
            exteriorPower.ιMulti R (k + 1) (i.removeNth v) +
        ∑ i : Fin (k + 1), ∑ j ≥ i, (-1 : ℤ) ^ (i + j + 1 : ℕ) •
          u ⊗ₜ exteriorPower.ιMulti R (k + 1)
            (Matrix.vecCons ⁅v i.castSucc, v j.succ⁆ (j.removeNth (i.castSucc.removeNth v))) := by
  simp [d, LieModule.Cohomology.d_succ_apply, Finset.smul_sum, smul_comm u, smul_tmul' (R' := U)]

/-- The differential $`U(L) \otimes \bigwedge^2 L \to U(L) \otimes L` in degree two:
$`d(u \otimes x \land y) = u x \otimes y - u y \otimes x - u \otimes [x, y]`. -/
theorem d_one_tmul_ιMulti (u : U) (x y : L) :
    d R L 1 (u ⊗ₜ exteriorPower.ιMulti R 2 ![x, y]) =
      (u * _root_.UniversalEnvelopingAlgebra.ι R x) ⊗ₜ exteriorPower.ιMulti R 1 ![y] -
        (u * _root_.UniversalEnvelopingAlgebra.ι R y) ⊗ₜ exteriorPower.ιMulti R 1 ![x] -
          u ⊗ₜ exteriorPower.ιMulti R 1 ![⁅x, y⁆] := by
  have h₀ : Fin.removeNth 0 ![x, y] = ![y] := by ext i; fin_cases i; rfl
  have h₁ : Fin.removeNth 1 ![x, y] = ![x] := by ext i; fin_cases i; rfl
  rw [d_succ_tmul_ιMulti]
  simp [Fin.sum_univ_two, h₀, h₁, sub_eq_add_neg]

end standardComplex

/-- *The standard complex* $`\cdots \to U(L) \otimes \bigwedge^2 L \to U(L) \otimes L \to U(L)` of a
Lie algebra {lean}`L`: the chain complex of $`U(L)`-modules with $`U(L) \otimes \bigwedge^k L` in
degree $`k` and the differential {name}`standardComplex.d`. -/
noncomputable def standardComplex : ChainComplex (ModuleCat.{max u v} U) ℕ :=
  ChainComplex.of (fun k ↦ ModuleCat.of U (U ⊗[R] ⋀[R]^k L))
    (fun k ↦ ModuleCat.ofHom (standardComplex.d R L k)) fun k ↦ by
      rw [← ModuleCat.ofHom_comp, standardComplex.d_comp_d, ModuleCat.ofHom_zero]

/-- The degree {lean}`k` term of the standard complex is $`U(L) \otimes \bigwedge^k L`. -/
@[simp]
theorem standardComplex_X (k : ℕ) :
    (standardComplex R L).X k = ModuleCat.of U (U ⊗[R] ⋀[R]^k L) := by
  rw [standardComplex, ChainComplex.of_X]

open CategoryTheory in
/-- The differential of the standard complex from degree $`k + 1` to degree {lean}`k` is
{name}`standardComplex.d`, once both terms are identified by {name}`standardComplex_X`. -/
@[simp]
theorem standardComplex_d (k : ℕ) :
    eqToHom (standardComplex_X R L (k + 1)).symm ≫ (standardComplex R L).d (k + 1) k ≫
      eqToHom (standardComplex_X R L k) = ModuleCat.ofHom (standardComplex.d R L k) := by
  unfold standardComplex
  simp

open CategoryTheory in
/-- The standard complex is exact in degree $`k + 1` exactly when the differentials
$`U(L) \otimes \bigwedge^{k+2} L \to U(L) \otimes \bigwedge^{k+1} L \to U(L) \otimes \bigwedge^k L`
are exact. -/
theorem standardComplex_exactAt_succ_iff (k : ℕ) :
    (standardComplex R L).ExactAt (k + 1) ↔
      Function.Exact (standardComplex.d R L (k + 1)) (standardComplex.d R L k) := by
  rw [HomologicalComplex.exactAt_iff' _ (k + 1 + 1) (k + 1) k (by simp) (by simp),
    ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
  unfold standardComplex
  simp

namespace standardComplex

/-- The augmentation $`U(L) \otimes \bigwedge^0 L \to R` of the standard complex,
$`u \otimes 1 \mapsto \varepsilon(u)` for the counit {name}`ε` of $`U(L)`. It is semilinear over the
counit, that is, $`U(L)`-linear for {lean}`R` with scalars restricted along the counit
({name (scope := "Mathlib.Algebra.Category.ModuleCat.ChangeOfRings")}`ModuleCat.semilinearMapAddEquiv`):
$`\varepsilon(u \cdot z) = \varepsilon(u) \varepsilon(z)`. -/
noncomputable def ε : U ⊗[R] ⋀[R]^0 L →ₛₗ[(Bialgebra.counitAlgHom R U : U →+* R)] R :=
  (Bialgebra.counitAlgHom R U : U →+* R).toSemilinearMap ∘ₛₗ
    ((AlgebraTensorModule.congr (LinearEquiv.refl U U) (exteriorPower.zeroEquiv R L)).trans
      (AlgebraTensorModule.rid R U U)).toLinearMap

variable {R L}

/-- The augmentation sends $`u \otimes y` to $`\varepsilon(u) y`, identifying $`\bigwedge^0 L` with
{lean}`R`.
-/
@[simp]
theorem ε_tmul (u : U) (y : ⋀[R]^0 L) :
    ε R L (u ⊗ₜ y) = Coalgebra.counit (R := R) u * exteriorPower.zeroEquiv R L y := by
  simp [ε, mul_comm]

/-- The augmentation sends $`u \otimes 1` to $`\varepsilon(u)`. -/
theorem ε_tmul_ιMulti (u : U) (v : Fin 0 → L) :
    ε R L (u ⊗ₜ exteriorPower.ιMulti R 0 v) = Coalgebra.counit (R := R) u := by
  simp

/-- The augmentation vanishes on the image of the differential. -/
@[simp]
theorem ε_d (w : U ⊗[R] ⋀[R]^1 L) : ε R L (d R L 0 w) = 0 := by
  induction w using TensorProduct.inductionOn with
  | tmul u y =>
    obtain ⟨x, rfl⟩ := (exteriorPower.oneEquiv R L).symm.surjective y
    simp [exteriorPower.oneEquiv_symm_apply, Bialgebra.counit_mul]
  | add w w' hw hw' => rw [map_add, map_add, hw, hw', add_zero]

variable (R L)

/-- The augmentation is surjective. -/
theorem ε_surjective : Function.Surjective (ε R L) := fun r ↦
  ⟨algebraMap R U r ⊗ₜ exteriorPower.ιMulti R 0 ![], by simp⟩

/-- *The augmented standard complex is exact in degree zero*: the kernel of the augmentation
$`U(L) \to R` is the image of $`d : U(L) \otimes L \to U(L)`, the left ideal generated by {lean}`L`.
-/
theorem exact_d_zero_ε : Function.Exact (d R L 0) (ε R L) := by
  -- `U(L) ⊗ ⋀⁰ L` is `U(L)`, with inverse `u ↦ u ⊗ 1`.
  let e : U ⊗[R] ⋀[R]^0 L ≃ₗ[U] U :=
    (AlgebraTensorModule.congr (LinearEquiv.refl U U) (exteriorPower.zeroEquiv R L)).trans
      (AlgebraTensorModule.rid R U U)
  have he (u : U) : e.symm u = u ⊗ₜ exteriorPower.ιMulti R 0 ![] :=
    e.symm_apply_eq.mpr <| by simp [e]
  -- The left ideal generated by `L` is sent into the image of `d`.
  have hle : Ideal.span (Set.range (_root_.UniversalEnvelopingAlgebra.ι R)) ≤
      (LinearMap.range (d R L 0)).comap e.symm.toLinearMap := by
    rw [Ideal.span_le]
    rintro _ ⟨x, rfl⟩
    exact ⟨1 ⊗ₜ exteriorPower.ιMulti R 1 ![x], by simp [he]⟩
  intro z
  obtain ⟨u, rfl⟩ := e.symm.surjective z
  refine ⟨fun hu ↦ ?_, fun ⟨w, hw⟩ ↦ hw ▸ ε_d w⟩
  rw [he, ε_tmul_ιMulti] at hu
  have hu' : u ∈ Ideal.span (Set.range (_root_.UniversalEnvelopingAlgebra.ι R)) := by
    rw [← UniversalEnvelopingAlgebra.augmentation_toIdeal_eq_span_range_ι]
    exact HopfIdeal.mem_toIdeal.mpr ((HopfIdeal.mem_augmentation R U).mpr hu)
  exact hle hu'

end standardComplex

end TauCeti.LieAlgebra
