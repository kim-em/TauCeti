/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import TauCeti.Algebra.Homology.Homotopy
public import TauCeti.Algebra.Homology.Linear
public import TauCeti.Algebra.Module.Torsion.PrimaryComponent
public import TauCeti.LinearAlgebra.ExteriorAlgebra.Contraction
public import TauCeti.LinearAlgebra.ExteriorPower.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The Koszul complex of a linear functional

For a linear functional $`\varphi : M \to R` on a module over a commutative ring, the Koszul complex
$`K(\varphi)` is the chain complex $`\cdots \to \bigwedge^3 M \to \bigwedge^2 M \to M \to R` with
$`K(\varphi)_n = \bigwedge^n M` and differential the contraction by $`\varphi`,
$`d(v_0 \land \cdots \land v_n) = \sum_i (-1)^i \varphi(v_i)\, v_0 \land \cdots \land \widehat{v_i} \land \cdots \land v_n`.
For a finite sequence $`x = (x_1, \ldots, x_n)` in $`R`, the functional $`v \mapsto \sum_i v_i x_i`
on $`R^n` gives the Koszul complex $`K(x)` of the sequence, whose zeroth homology is
$`R / (x_1, \ldots, x_n)`.

## Main declarations

* {forward}`TauCeti.koszulComplex` φ: the Koszul complex of $`\varphi`, as an $`\mathbb{N}`-indexed
  chain complex of $`R`-modules.
* {forward}`TauCeti.koszulDifferential` φ n: its differential
  $`\bigwedge^{n+1} M \to \bigwedge^n M`, the contraction by $`\varphi`, with the
  alternating-deletion formula {forward}`TauCeti.koszulDifferential_ιMulti`, and
  {forward}`TauCeti.koszulDifferentialₗ`, the differential as a bilinear map in $`\varphi` and the
  exterior vector.
* {forward}`TauCeti.zeroEquiv_koszulDifferential_zero`: under $`\bigwedge^0 M \cong R` and
  $`\bigwedge^1 M \cong M`, the first differential is $`\varphi` itself.
* {forward}`TauCeti.exact_koszulDifferential_of_retract`: exactness of a Koszul complex passes to a
  retract along linear maps compatible with the functionals.
* {forward}`TauCeti.exact_koszulDifferential_of_subsingleton`: the Koszul complex on the zero module
  is exact in positive degrees.
* {forward}`TauCeti.map_fst_koszulDifferential_coprod`: the coordinate formula for the differential
  after adjoining one scalar to a linear functional.
* {forward}`TauCeti.wedgeLeft_comp_add_map_inl_comp`: the splitting $`z = a + e \land b` of
  $`\bigwedge^{n+1} (M \times R)` into $`a \in \bigwedge^{n+1} M` and $`b \in \bigwedge^n M`, with
  $`e = (0, 1)`, together with the component identities
  {forward}`TauCeti.map_fst_koszulDifferential_snd_comp_wedgeLeft` and
  {forward}`TauCeti.map_fst_koszulDifferential_snd_comp_map_inl`. The pure exterior-power component
  identities are in {module -checked}`TauCeti.LinearAlgebra.ExteriorPower.Prod.Basic`.
* {forward}`TauCeti.koszulComplex.exactAt_succ_iff`: $`H_{k+1}(K(\varphi)) = 0` exactly when the
  Koszul differentials out of and into $`\bigwedge^{k+1} M` are exact.
* {forward}`TauCeti.koszulComplex.map`: the chain map $`K(\varphi) \to K(\psi)` induced by a linear
  map $`g` with $`\psi \circ g = \varphi`, functorial in $`g`.
* {forward}`TauCeti.koszulComplex.mapIso`: the isomorphism induced by a linear equivalence.
* {forward}`TauCeti.koszulComplex.smulHomotopy`: for $`m : M`, exterior multiplication by $`m` is a
  null-homotopy of multiplication by $`\varphi(m)`, so that $`\varphi(m)` annihilates the Koszul
  homology ({forward}`TauCeti.koszulComplex.smul_homology_eq_zero`).
* {forward}`TauCeti.koszulComplex.homologyZeroEquiv`: $`H_0(K(\varphi)) \simeq R / \varphi(M)`, and
  its specialization {forward}`TauCeti.koszulComplex.homologyZeroEquivSpan` to
  $`H_0(K(x)) \simeq R / (x_1, \ldots, x_n)` for a finite sequence.

## References

* [The Stacks Project, Tags 0622, 0623 and 0624](https://stacks.math.columbia.edu/tag/0621)
* [The Stacks Project, Tag 0626](https://stacks.math.columbia.edu/tag/0626) (Lemma 15.29.5,
  $`f = de + ed` for $`f = \varphi(e)`), for {forward}`TauCeti.koszulComplex.smulHomotopy`, and
  [Tag 0663](https://stacks.math.columbia.edu/tag/0663) (Lemma 15.29.6, multiplication by $`f_i` is
  null-homotopic, so $`(f_1, \ldots, f_r)` annihilates the Koszul homology), for
  {forward}`TauCeti.koszulComplex.smul_homology_eq_zero`

The interface (the Koszul complex of a linear functional with exterior-power terms, the
alternating-deletion differential, {forward (full := TauCeti.koszulComplex.map)}`koszulComplex.map`
along $`\psi \circ g = \varphi`, and the homotopy $`d(m \land v) + m \land d(v) = \varphi(m) v`)
follows the design of Nailin Guan in the Mathlib pull requests
[mathlib4#43708](https://github.com/leanprover-community/mathlib4/pull/43708) (definition of the
Koszul complex) and [mathlib4#43706](https://github.com/leanprover-community/mathlib4/pull/43706)
(homotopy of the Koszul complex). No code from those pull requests is vendored here.
-/

public section

noncomputable section

universe u v

open CategoryTheory CliffordAlgebra

namespace TauCeti

variable {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M] [Module R M]

section Differential

variable (φ : Module.Dual R M)

/-- The Koszul differential $`\bigwedge^{n+1} M \to \bigwedge^n M` of a linear functional {lean}`φ`:
the contraction by {lean}`φ`,
$`v_0 \land \cdots \land v_n \mapsto \sum_i (-1)^i \varphi(v_i)\, v_0 \land \cdots \land \widehat{v_i} \land \cdots \land v_n`
(see {forward}`koszulDifferential_ιMulti`). -/
def koszulDifferential (n : ℕ) : ⋀[R]^(n + 1) M →ₗ[R] ⋀[R]^n M :=
  (contractLeft (Q := (0 : QuadraticForm R M)) φ).restrict fun _ hx ↦
    ExteriorAlgebra.contractLeft_mem_exteriorPower φ hx

/-- The Koszul differential is the contraction by {lean}`φ`. -/
@[simp]
theorem coe_koszulDifferential_apply (n : ℕ) (x : ⋀[R]^(n + 1) M) :
    (koszulDifferential φ n x : ExteriorAlgebra R M) =
      contractLeft (Q := (0 : QuadraticForm R M)) φ x :=
  (rfl)

/-- The Koszul differential on a wedge product of vectors is the alternating sum of deletions:
$`d(v_0 \land \cdots \land v_n) = \sum_i (-1)^i \varphi(v_i)\, v_0 \land \cdots \land \widehat{v_i} \land \cdots \land v_n`.
-/
theorem koszulDifferential_ιMulti (n : ℕ) (v : Fin (n + 1) → M) :
    koszulDifferential φ n (exteriorPower.ιMulti R (n + 1) v) =
      ∑ i : Fin (n + 1), ((-1 : R) ^ (i : ℕ) * φ (v i)) •
        exteriorPower.ιMulti R n (i.removeNth v) := by
  ext
  simp only [coe_koszulDifferential_apply, exteriorPower.ιMulti_apply_coe,
    ExteriorAlgebra.contractLeft_ιMulti, Submodule.coe_sum, Submodule.coe_smul]

/-- The Koszul differential squares to zero. -/
@[simp]
theorem koszulDifferential_comp_koszulDifferential (n : ℕ) :
    koszulDifferential φ n ∘ₗ koszulDifferential φ (n + 1) = 0 :=
  LinearMap.ext fun x ↦ Subtype.ext (contractLeft_contractLeft φ x.val)

/-- The Koszul differential squares to zero, elementwise. -/
@[simp]
theorem koszulDifferential_koszulDifferential (n : ℕ) (x : ⋀[R]^(n + 2) M) :
    koszulDifferential φ n (koszulDifferential φ (n + 1) x) = 0 :=
  LinearMap.congr_fun (koszulDifferential_comp_koszulDifferential φ n) x

variable (R M) in
/-- The Koszul differential $`(\varphi, v) \mapsto d_{\varphi} v` as a bilinear map, linear in the
functional $`\varphi` as well as in $`v`. -/
def koszulDifferentialₗ (n : ℕ) : Module.Dual R M →ₗ[R] ⋀[R]^(n + 1) M →ₗ[R] ⋀[R]^n M where
  toFun ψ := koszulDifferential ψ n
  map_add' _ _ := LinearMap.ext fun _ ↦ Subtype.ext <| by simp
  map_smul' _ _ := LinearMap.ext fun _ ↦ Subtype.ext <| by simp

@[simp]
theorem koszulDifferentialₗ_apply (n : ℕ) : koszulDifferentialₗ R M n φ = koszulDifferential φ n :=
  (rfl)

/-- The Koszul differential of $`-\varphi` is the negative of that of {lean}`φ`. -/
@[simp]
theorem koszulDifferential_neg (n : ℕ) :
    koszulDifferential (-φ) n = -koszulDifferential φ n :=
  map_neg (koszulDifferentialₗ R M n) φ

/-- *The first Koszul differential is {lean}`φ`*: under the identifications $`\bigwedge^0 M \cong R`
and $`\bigwedge^1 M \cong M`, the differential $`\bigwedge^1 M \to \bigwedge^0 M` is {lean}`φ`. -/
theorem zeroEquiv_comp_koszulDifferential_zero :
    (exteriorPower.zeroEquiv R M).toLinearMap ∘ₗ koszulDifferential φ 0 =
      φ ∘ₗ (exteriorPower.oneEquiv R M).toLinearMap := by
  refine exteriorPower.linearMap_ext (AlternatingMap.ext fun v ↦ ?_)
  simp [koszulDifferential_ιMulti]

/-- *The first Koszul differential is {lean}`φ`*, elementwise. -/
@[simp]
theorem zeroEquiv_koszulDifferential_zero (x : ⋀[R]^1 M) :
    exteriorPower.zeroEquiv R M (koszulDifferential φ 0 x) = φ (exteriorPower.oneEquiv R M x) :=
  LinearMap.congr_fun (zeroEquiv_comp_koszulDifferential_zero φ) x

/-- The first Koszul differential sends a vector, viewed in $`\bigwedge^1 M`, to its value under
{lean}`φ`, viewed in $`\bigwedge^0 M`. -/
@[simp]
theorem koszulDifferential_zero_oneEquiv_symm (m : M) :
    koszulDifferential φ 0 ((exteriorPower.oneEquiv R M).symm m) =
      φ m • (exteriorPower.zeroEquiv R M).symm 1 := by
  apply (exteriorPower.zeroEquiv R M).injective
  simp

/-- In degree two, the Koszul differential sends $`u \land v` to $`\varphi(u) v - \varphi(v) u`. -/
@[simp]
theorem oneEquiv_koszulDifferential_one (v : Fin 2 → M) :
    exteriorPower.oneEquiv R M (koszulDifferential φ 1 (exteriorPower.ιMulti R 2 v)) =
      φ (v 0) • v 1 - φ (v 1) • v 0 := by
  simp [koszulDifferential_ιMulti, Fin.sum_univ_two, Fin.removeNth_apply,
    Fin.tail, sub_eq_add_neg]

/-- The image of the first Koszul differential, transported along $`\bigwedge^0 M \cong R`, is the
image of {lean}`φ`. -/
theorem map_zeroEquiv_range_koszulDifferential_zero :
    (LinearMap.range (koszulDifferential φ 0)).map (exteriorPower.zeroEquiv R M).toLinearMap =
      LinearMap.range φ := by
  rw [← LinearMap.range_comp, zeroEquiv_comp_koszulDifferential_zero,
    LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range _)]

/-- The Koszul differential is natural: if $`\psi \circ g = \varphi`, then $`\bigwedge g`
intertwines the Koszul differentials of {lean}`φ` and {lean}`ψ`. -/
theorem koszulDifferential_comp_map {N : Type*} [AddCommGroup N] [Module R N]
    {ψ : Module.Dual R N} {g : M →ₗ[R] N} (h : ψ ∘ₗ g = φ) (n : ℕ) :
    koszulDifferential ψ n ∘ₗ exteriorPower.map (n + 1) g =
      exteriorPower.map n g ∘ₗ koszulDifferential φ n :=
  LinearMap.ext fun x ↦ Subtype.ext <| by simp [ExteriorAlgebra.contractLeft_map, h]

/-- The Koszul differential is natural, elementwise: $`\bigwedge g` carries the Koszul differential
of $`\psi \circ g` to that of {lean}`ψ`. -/
@[simp]
theorem koszulDifferential_map {N : Type*} [AddCommGroup N] [Module R N]
    (ψ : Module.Dual R N) (g : M →ₗ[R] N) (n : ℕ) (x : ⋀[R]^(n + 1) M) :
    koszulDifferential ψ n (exteriorPower.map (n + 1) g x) =
      exteriorPower.map n g (koszulDifferential (ψ ∘ₗ g) n x) :=
  LinearMap.congr_fun (koszulDifferential_comp_map _ rfl n) x

/-- The $`\bigwedge M`-component of the Koszul differential of the functional
$`(m, r) \mapsto \varphi m + r x` on $`M \times R` (the Koszul complex $`K(\varphi, x)` of {lean}`φ`
with {lean}`x` adjoined). Write $`e = (0, 1)` and $`z = a + e \land b` with
$`a \in \bigwedge^{k+1} M` and $`b \in \bigwedge^k M` embedded along {name}`LinearMap.inl`; then
$`\bigwedge \operatorname{fst}(z) = a` and
$`\bigwedge \operatorname{fst}(d_{\operatorname{snd}}(z)) = b`, where $`d_{\operatorname{snd}}` is
the Koszul differential of {name}`LinearMap.snd`. Applying $`\bigwedge \operatorname{fst}` to the
differential of {lean}`z` gives $`d(a) + x b`, which is the right-hand side below. -/
theorem map_fst_koszulDifferential_coprod (x : R) (k : ℕ) (z : ⋀[R]^(k + 1) (M × R)) :
    exteriorPower.map k (LinearMap.fst R M R)
        (koszulDifferential (φ.coprod (LinearMap.toSpanSingleton R R x)) k z) =
      koszulDifferential φ k (exteriorPower.map (k + 1) (LinearMap.fst R M R) z) +
        x • exteriorPower.map k (LinearMap.fst R M R)
          (koszulDifferential (LinearMap.snd R M R) k z) :=
  Subtype.ext <| by
    simp only [exteriorPower.coe_map, coe_koszulDifferential_apply, Submodule.coe_add,
      Submodule.coe_smul, ExteriorAlgebra.map_fst_contractLeft_coprod]

/-- The $`b`-component $`\bigwedge \operatorname{fst}(d_{\operatorname{snd}}(z))` of
$`z = e \land b` in $`\bigwedge^{n+1} (M \times R)` is $`b`, for $`e = (0, 1)` and
$`b \in \bigwedge^n M`. -/
theorem map_fst_koszulDifferential_snd_comp_wedgeLeft (n : ℕ) :
    (exteriorPower.map n (LinearMap.fst R M R) ∘ₗ koszulDifferential (LinearMap.snd R M R) n) ∘ₗ
        (ExteriorAlgebra.wedgeLeft (LinearMap.inr R M R 1) n ∘ₗ
          exteriorPower.map n (LinearMap.inl R M R)) = LinearMap.id :=
  LinearMap.ext fun b ↦ Subtype.ext <| by
    simpa [contractLeft_ι_mul, ExteriorAlgebra.contractLeft_map, LinearMap.snd_comp_inl] using
      ExteriorAlgebra.leftInverse_map_fst_map_inl (N := R) b.val

/-- The $`b`-component $`\bigwedge \operatorname{fst}(d_{\operatorname{snd}}(a))` of
$`a \in \bigwedge^{n+1} M \subseteq \bigwedge^{n+1} (M \times R)` is zero. -/
theorem map_fst_koszulDifferential_snd_comp_map_inl (n : ℕ) :
    (exteriorPower.map n (LinearMap.fst R M R) ∘ₗ koszulDifferential (LinearMap.snd R M R) n) ∘ₗ
        exteriorPower.map (n + 1) (LinearMap.inl R M R) = 0 :=
  LinearMap.ext fun b ↦ Subtype.ext <| by
    simp [LinearMap.snd_comp_inl]

/-- *The splitting $`z = a + e \land b`* in $`\bigwedge^{n+1} (M \times R)`, with $`e = (0, 1)`,
$`a = \bigwedge \operatorname{fst}(z)` and
$`b = \bigwedge \operatorname{fst}(d_{\operatorname{snd}}(z))`, where $`d_{\operatorname{snd}}` is
the Koszul differential of {name}`LinearMap.snd`. Together with
{name (scope := "TauCeti.LinearAlgebra.ExteriorPower.Prod.Basic")}`TauCeti.exteriorPower.map_fst_comp_map_inl`,
{name (scope := "TauCeti.LinearAlgebra.ExteriorPower.Prod.Basic")}`TauCeti.exteriorPower.map_fst_comp_wedgeLeft`,
{name}`map_fst_koszulDifferential_snd_comp_wedgeLeft` and
{name}`map_fst_koszulDifferential_snd_comp_map_inl`, it identifies $`\bigwedge^{n+1} (M \times R)`
with $`\bigwedge^{n+1} M \oplus \bigwedge^n M`. -/
theorem wedgeLeft_comp_add_map_inl_comp (n : ℕ) :
    (ExteriorAlgebra.wedgeLeft (LinearMap.inr R M R 1) n ∘ₗ
          exteriorPower.map n (LinearMap.inl R M R)) ∘ₗ
        (exteriorPower.map n (LinearMap.fst R M R) ∘ₗ
          koszulDifferential (LinearMap.snd R M R) n) +
      exteriorPower.map (n + 1) (LinearMap.inl R M R) ∘ₗ
        exteriorPower.map (n + 1) (LinearMap.fst R M R) = LinearMap.id :=
  LinearMap.ext fun z ↦ Subtype.ext <| by
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply, Submodule.coe_add,
      ExteriorAlgebra.coe_wedgeLeft_apply, exteriorPower.coe_map, coe_koszulDifferential_apply]
    rw [add_comm]
    exact ExteriorAlgebra.map_inl_map_fst_add_ι_inr_mul_contractLeft_snd z.val

variable {φ} in
/-- *Exactness passes to retracts.* If $`g : M \to N` has a retraction {lean}`h` and
$`\psi = \varphi \circ h` (so that also $`\varphi = \psi \circ g`), then the Koszul complex
$`K(\varphi)` is a retract of $`K(\psi)`, and exactness of $`K(\psi)` at $`\bigwedge^{n+1} N`
implies exactness of $`K(\varphi)` at $`\bigwedge^{n+1} M`. -/
theorem exact_koszulDifferential_of_retract {N : Type*} [AddCommGroup N] [Module R N]
    {ψ : Module.Dual R N} (g : M →ₗ[R] N) (h : N →ₗ[R] M) (hhg : h ∘ₗ g = LinearMap.id)
    (hψ : φ ∘ₗ h = ψ) (n : ℕ)
    (hex : Function.Exact (koszulDifferential ψ (n + 1)) (koszulDifferential ψ n)) :
    Function.Exact (koszulDifferential φ (n + 1)) (koszulDifferential φ n) := by
  have hφ : ψ ∘ₗ g = φ := by rw [← hψ, LinearMap.comp_assoc, hhg, LinearMap.comp_id]
  refine LinearMap.exact_of_comp_of_mem_range
    (koszulDifferential_comp_koszulDifferential φ n) fun z hz ↦ ?_
  obtain ⟨y, hy⟩ := (hex (exteriorPower.map (n + 1) g z)).1 (by
    rw [koszulDifferential_map, hφ, hz, map_zero])
  refine ⟨exteriorPower.map (n + 2) h y, ?_⟩
  rw [koszulDifferential_map, hψ, hy]
  simp only [← LinearMap.comp_apply, ← exteriorPower.map_comp, hhg,
    exteriorPower.map_id, LinearMap.id_apply]

variable {φ} in
/-- The Koszul complex of a functional on the zero module is exact in positive degrees, since the
exterior powers $`\bigwedge^{n+1} M` vanish. -/
theorem exact_koszulDifferential_of_subsingleton [Subsingleton M] (n : ℕ) :
    Function.Exact (koszulDifferential φ (n + 1)) (koszulDifferential φ n) := by
  intro z
  obtain rfl : z = 0 := by
    rcases subsingleton_or_nontrivial R with _ | _
    · exact (Module.subsingleton R _).elim z 0
    · exact exteriorPower.eq_zero_of_finrank_lt _
        (by rw [Module.finrank_zero_of_subsingleton]; omega) z
  exact ⟨fun _ ↦ ⟨0, map_zero _⟩, fun _ ↦ map_zero _⟩

/-- The Koszul homotopy identity in degree zero: $`d(m \land r) = \varphi(m) r` for
$`r \in \bigwedge^0 M`. -/
theorem koszulDifferential_comp_wedgeLeft_zero (m : M) :
    koszulDifferential φ 0 ∘ₗ ExteriorAlgebra.wedgeLeft m 0 = φ m • LinearMap.id :=
  LinearMap.ext fun x ↦ Subtype.ext <| by
    simp [contractLeft_ι_mul, ExteriorAlgebra.contractLeft_eq_zero_of_mem_exteriorPower_zero φ
        x.property]

/-- The Koszul homotopy identity in positive degrees: $`m \land d(v) + d(m \land v) = \varphi(m) v`.
-/
theorem wedgeLeft_comp_koszulDifferential_add (m : M) (n : ℕ) :
    ExteriorAlgebra.wedgeLeft m n ∘ₗ koszulDifferential φ n +
        koszulDifferential φ (n + 1) ∘ₗ ExteriorAlgebra.wedgeLeft m (n + 1) =
      φ m • LinearMap.id :=
  LinearMap.ext fun x ↦ Subtype.ext <| by simp [contractLeft_ι_mul]

end Differential

/-- The *Koszul complex* $`K(\varphi)` of a linear functional $`\varphi : M \to R`: the
$`\mathbb{N}`-indexed chain complex with $`K(\varphi)_n = \bigwedge^n M` and differential
{lean}`koszulDifferential φ`, the contraction by {lean}`φ`.

The body is exposed so that the terms of the complex are definitionally the exterior powers, and
elements of {lean}`(koszulComplex φ).X` at degree $`n` can be used as elements of $`\bigwedge^n M`.
-/
@[expose] def koszulComplex (φ : Module.Dual R M) : ChainComplex (ModuleCat.{max u v} R) ℕ :=
  ChainComplex.of (fun n ↦ ModuleCat.of R (⋀[R]^n M))
    (fun n ↦ ModuleCat.ofHom (koszulDifferential φ n))
    fun n ↦ ModuleCat.hom_ext (koszulDifferential_comp_koszulDifferential φ n)

section

variable (φ : Module.Dual R M)

/-- The terms of the Koszul complex are the exterior powers. -/
@[simp]
theorem koszulComplex_X (n : ℕ) : (koszulComplex φ).X n = ModuleCat.of R (⋀[R]^n M) :=
  (rfl)

/-- The differential of the Koszul complex is the Koszul differential. -/
theorem koszulComplex_d (n : ℕ) :
    (koszulComplex φ).d (n + 1) n = ModuleCat.ofHom (koszulDifferential φ n) := by
  simp [koszulComplex]

/-- The differential of the Koszul complex is the Koszul differential, elementwise. -/
@[simp]
theorem koszulComplex_d_apply (n : ℕ) (x : ⋀[R]^(n + 1) M) :
    ((koszulComplex φ).d (n + 1) n).hom x = koszulDifferential φ n x :=
  congr($(koszulComplex_d φ n).hom x)

end

namespace koszulComplex

variable (φ : Module.Dual R M)

/-- The Koszul complex $`K(\varphi)` is exact at $`\bigwedge^{k+1} M`, i.e.
$`H_{k+1}(K(\varphi)) = 0`, exactly when the Koszul differentials
$`\bigwedge^{k+2} M \to \bigwedge^{k+1} M \to \bigwedge^k M` are exact. -/
theorem exactAt_succ_iff (k : ℕ) :
    (koszulComplex φ).ExactAt (k + 1) ↔
      Function.Exact (koszulDifferential φ (k + 1)) (koszulDifferential φ k) := by
  rw [HomologicalComplex.exactAt_iff' _ (k + 2) (k + 1) k (by simp) (by simp),
    ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
  simp only [HomologicalComplex.shortComplexFunctor'_obj_f,
    HomologicalComplex.shortComplexFunctor'_obj_g, koszulComplex_d]
  -- `ModuleCat.Hom.hom (ModuleCat.ofHom f)` is `f`; `ModuleCat.hom_ofHom` does not rewrite here
  -- because the terms of `koszulComplex φ` are only definitionally the exterior powers.
  rfl

section Map

variable {N P : Type v} [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]
  {φ} {ψ : Module.Dual R N} {χ : Module.Dual R P}

/-- The chain map $`K(\varphi) \to K(\psi)` induced by a linear map $`g : M \to N` with
$`\psi \circ g = \varphi`: in degree $`n` it is $`\bigwedge^n g`. -/
def map (g : M →ₗ[R] N) (h : ψ ∘ₗ g = φ) : koszulComplex φ ⟶ koszulComplex ψ :=
  ChainComplex.ofHom (fun n ↦ ModuleCat.ofHom (exteriorPower.map n g)) fun n ↦ by
    rw [koszulComplex_d, koszulComplex_d]
    exact ModuleCat.hom_ext (koszulDifferential_comp_map _ h n)

/-- In degree {lean}`n`, the chain map induced by {lean}`g` is $`\bigwedge^n g`. -/
@[simp]
theorem map_f (g : M →ₗ[R] N) (h : ψ ∘ₗ g = φ) (n : ℕ) :
    (map g h).f n = ModuleCat.ofHom (exteriorPower.map n g) := by
  rfl

/-- The identity of {lean}`M` induces the identity of $`K(\varphi)`. -/
@[simp]
theorem map_id : map (φ := φ) LinearMap.id (LinearMap.comp_id φ) = 𝟙 (koszulComplex φ) := by
  ext n : 1
  rw [map_f, exteriorPower.map_id, HomologicalComplex.id_f]
  exact ModuleCat.ofHom_id

/-- The chain map induced by a composite is the composite of the induced chain maps. -/
@[reassoc]
theorem map_comp (g : M →ₗ[R] N) (h : ψ ∘ₗ g = φ) (g' : N →ₗ[R] P) (h' : χ ∘ₗ g' = ψ) :
    map (g' ∘ₗ g) (by rw [← LinearMap.comp_assoc, h', h]) = map g h ≫ map g' h' := by
  ext n : 1
  rw [map_f, HomologicalComplex.comp_f, map_f, map_f, exteriorPower.map_comp]
  exact ModuleCat.ofHom_comp _ _

/-- The isomorphism $`K(\varphi) \cong K(\psi)` induced by a linear equivalence $`e : M \simeq N`
with $`\psi \circ e = \varphi`; in degree $`n` it is $`\bigwedge^n e`. -/
def mapIso (e : M ≃ₗ[R] N) (h : ψ ∘ₗ e.toLinearMap = φ) :
    koszulComplex φ ≅ koszulComplex ψ where
  hom := map e.toLinearMap h
  inv := map e.symm.toLinearMap (by rw [← h, LinearMap.comp_assoc, e.comp_symm, LinearMap.comp_id])
  hom_inv_id := by
    rw [← map_comp, ← map_id]
    congr 1
    exact e.symm_comp
  inv_hom_id := by
    rw [← map_comp, ← map_id]
    congr 1
    exact e.comp_symm

/-- The isomorphism induced by a linear equivalence {lean}`e` is the chain map induced by {lean}`e`.
-/
@[simp]
theorem mapIso_hom (e : M ≃ₗ[R] N) (h : ψ ∘ₗ e.toLinearMap = φ) :
    (mapIso e h).hom = map e.toLinearMap h :=
  (rfl)

/-- The inverse of the isomorphism induced by {lean}`e` is the chain map induced by {lean}`e.symm`.
-/
@[simp]
theorem mapIso_inv (e : M ≃ₗ[R] N) (h : ψ ∘ₗ e.toLinearMap = φ) :
    (mapIso e h).inv =
      map e.symm.toLinearMap (by rw [← h, LinearMap.comp_assoc, e.comp_symm, LinearMap.comp_id]) :=
  (rfl)

end Map

section Homotopy

/-- *Koszul homotopy*: for $`m : M`, exterior multiplication $`v \mapsto m \land v` is a
null-homotopy of multiplication by $`\varphi(m)` on $`K(\varphi)`; see
{name}`koszulDifferential_comp_wedgeLeft_zero` and {name}`wedgeLeft_comp_koszulDifferential_add`. -/
def smulHomotopy (m : M) : Homotopy (φ m • 𝟙 (koszulComplex φ)) 0 :=
  Homotopy.mkChainComplex _ (fun n ↦ ModuleCat.ofHom (ExteriorAlgebra.wedgeLeft m n))
    (ModuleCat.hom_ext (koszulDifferential_comp_wedgeLeft_zero φ m).symm)
    fun n ↦ by
      rw [koszulComplex_d, koszulComplex_d]
      exact ModuleCat.hom_ext (wedgeLeft_comp_koszulDifferential_add φ m n).symm

/-- The components of the Koszul homotopy are exterior multiplication by {lean}`m`. -/
@[simp]
theorem smulHomotopy_hom (m : M) (n : ℕ) :
    (smulHomotopy φ m).hom n (n + 1) = ModuleCat.ofHom (ExteriorAlgebra.wedgeLeft m n) :=
  Homotopy.mkChainComplex_hom_succ _ _ _ _ n

/-- *Every value of {lean}`φ` annihilates the Koszul homology*: $`\varphi(m) \cdot z = 0` for every
class {lean}`z` in every homology module of $`K(\varphi)`. -/
theorem smul_homology_eq_zero (m : M) (n : ℕ) (z : (koszulComplex φ).homology n) :
    φ m • z = 0 := by
  have h := (smulHomotopy φ m).homologyMap_eq n
  rw [HomologicalComplex.homologyMap_smul, HomologicalComplex.homologyMap_id,
    HomologicalComplex.homologyMap_zero] at h
  simpa using congr(($h).hom z)

/-- The image ideal of the functional annihilates Koszul homology. -/
theorem range_le_annihilator_homology (n : ℕ) :
    LinearMap.range φ ≤ Module.annihilator R ((koszulComplex φ).homology n) := by
  rintro _ ⟨m, rfl⟩
  exact Module.mem_annihilator.mpr (smul_homology_eq_zero φ m n)

/-- Koszul homology is power torsion for the image ideal of the functional. -/
@[simp]
theorem primaryComponent_homology_eq_top (n : ℕ) :
    Ideal.primaryComponent ((koszulComplex φ).homology n) (LinearMap.range φ) = ⊤ :=
  Ideal.primaryComponent_eq_top_of_le_annihilator _ (n := 1)
    ((pow_one _).trans_le (range_le_annihilator_homology φ n))

end Homotopy

section HomologyZero

/-- $`H_0(K(\varphi))` is the cokernel of the first differential $`\bigwedge^1 M \to \bigwedge^0 M`.
-/
private def homologyZeroIso :
    (koszulComplex φ).homology 0 ≅
      ModuleCat.of R (⋀[R]^0 M ⧸ LinearMap.range (koszulDifferential φ 0)) :=
  (koszulComplex φ).isoHomologyι₀ ≪≫
    (koszulComplex φ).opcyclesIsoSc' 1 0 0 (by simp) (by simp) ≪≫
      ((koszulComplex φ).sc' 1 0 0).moduleCatOpcyclesIso

private theorem pOpcycles_comp_homologyZeroIso_hom :
    (koszulComplex φ).pOpcycles 0 ≫ (koszulComplex φ).isoHomologyι₀.inv ≫
        (homologyZeroIso φ).hom =
      ModuleCat.ofHom (LinearMap.range (koszulDifferential φ 0)).mkQ := by
  have h := ((koszulComplex φ).pOpcycles_opcyclesIsoSc'_hom_assoc 1 0 0 (by simp) (by simp)
    ((koszulComplex φ).sc' 1 0 0).moduleCatOpcyclesIso.hom).trans
      ((koszulComplex φ).sc' 1 0 0).pOpcycles_comp_moduleCatOpcyclesIso_hom
  simp only [homologyZeroIso, Iso.trans_hom, Iso.inv_hom_id_assoc]
  -- The codomain of `homologyZeroIso` is that of `moduleCatOpcyclesIso` with `sc'` unfolded.
  exact h

/-- *Zeroth Koszul homology*: $`H_0(K(\varphi)) \simeq R / \varphi(M)`. It is the cokernel of the
first differential, transported along $`\bigwedge^0 M \cong R`; see
{forward}`homologyZeroEquiv_apply`. -/
def homologyZeroEquiv : (koszulComplex φ).homology 0 ≃ₗ[R] R ⧸ LinearMap.range φ :=
  (homologyZeroIso φ).toLinearEquiv ≪≫ₗ
    Submodule.Quotient.equiv _ _ (exteriorPower.zeroEquiv R M)
      (map_zeroEquiv_range_koszulDifferential_zero φ)

/-- {name}`homologyZeroEquiv` sends the class of $`x \in \bigwedge^0 M` to the class of the
corresponding scalar. -/
@[simp]
theorem homologyZeroEquiv_apply (x : ⋀[R]^0 M) :
    homologyZeroEquiv φ
        ((koszulComplex φ).isoHomologyι₀.inv.hom (((koszulComplex φ).pOpcycles 0).hom x)) =
      Ideal.Quotient.mk _ (exteriorPower.zeroEquiv R M x) := by
  have hx : (homologyZeroIso φ).hom.hom
      ((koszulComplex φ).isoHomologyι₀.inv.hom (((koszulComplex φ).pOpcycles 0).hom x)) =
      (LinearMap.range (koszulDifferential φ 0)).mkQ x :=
    congr(($(pOpcycles_comp_homologyZeroIso_hom φ)).hom x)
  -- `simp` does not rewrite with `Iso.toLinearEquiv_apply` here, so expose `hx` by `rw` first.
  rw [homologyZeroEquiv, LinearEquiv.trans_apply, Iso.toLinearEquiv_apply, hx]
  simp

/-- *Zeroth Koszul homology of a finite sequence*: for $`x = (x_i)` in {lean}`R`, the Koszul complex
of the functional $`v \mapsto \sum_i v_i x_i` has $`H_0 \simeq R / (x_i)`. -/
def homologyZeroEquivSpan {ι : Type*} [Fintype ι] (x : ι → R) :
    (koszulComplex (Fintype.linearCombination R x)).homology 0 ≃ₗ[R]
      R ⧸ Ideal.span (Set.range x) :=
  homologyZeroEquiv _ ≪≫ₗ Submodule.quotEquivOfEq _ _ (Fintype.range_linearCombination R x)

/-- {name}`homologyZeroEquivSpan` sends the class of $`y \in \bigwedge^0 R^n` to the class of the
corresponding scalar modulo $`(x_i)`. -/
@[simp]
theorem homologyZeroEquivSpan_apply {ι : Type*} [Fintype ι] (x : ι → R)
    (y : ⋀[R]^0 (ι → R)) :
    homologyZeroEquivSpan x
        ((koszulComplex (Fintype.linearCombination R x)).isoHomologyι₀.inv.hom
          (((koszulComplex (Fintype.linearCombination R x)).pOpcycles 0).hom y)) =
      Ideal.Quotient.mk _ (exteriorPower.zeroEquiv R (ι → R) y) := by
  simpa [homologyZeroEquivSpan] using Submodule.quotEquivOfEq_mk _ _
    (Fintype.range_linearCombination R x) (exteriorPower.zeroEquiv R (ι → R) y)

end HomologyZero

end koszulComplex

end TauCeti
