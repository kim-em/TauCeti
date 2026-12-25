/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.HeckeRing.GL2.Gamma1.UpperTriCosets
public import TauCeti.NumberTheory.HeckeRing.Representation
public import TauCeti.NumberTheory.ModularForms.ModularSymbols.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Hecke operators on modular symbols

An integral matrix $`\delta \in \operatorname{GL}(2, \mathbb{Q})` acts on
$`\operatorname{Div}^0(\mathbb{P}^1(\mathbb{Q})) \otimes_R \operatorname{Sym}^w(R^2)` by
$`\delta \cdot (\{\alpha, \beta\} \otimes P) = \{\delta\alpha, \delta\beta\} \otimes (P \mid \operatorname{adj} \delta)`,
the Möbius action on the cusps tensored with the adjugate action
{name}`TauCeti.binaryFormAdjugateRep` on binary forms
({forward}`TauCeti.ModularSymbols.symbolIntRep`). On $`\operatorname{SL}(2, \mathbb{Z})` the
adjugate is the inverse, so this extends the action {name}`TauCeti.ModularSymbols.symbolRep` through
which the module of modular symbols $`\mathbb{M}_w(\Gamma; R)` is defined as coinvariants. It is the
action adjoint to Mathlib's weight-$`w + 2` slash action under the period pairing
$`\int_{\beta}^{\alpha} f(z) P(z, 1) dz`: substituting $`z \mapsto \delta z` gives
$`\langle\!\langle f \mid_{[k]} \delta, \{\alpha, \beta\} \otimes P \rangle\!\rangle = \langle\!\langle f, \delta \cdot (\{\alpha, \beta\} \otimes P) \rangle\!\rangle`
with no determinant factor.

For a double coset $`D = \Gamma_1' \delta \Gamma_2'` of a Hecke triple in
$`\operatorname{GL}(2, \mathbb{Q})` whose flanks are the images
$`\Gamma_i' = \operatorname{mapGL}(\Gamma_i)` (under {name}`Matrix.SpecialLinearGroup.mapGL` into
$`\operatorname{GL}(2, \mathbb{Q})`) of subgroups
$`\Gamma_1, \Gamma_2 \le \operatorname{SL}(2, \mathbb{Z})`, decomposed into right cosets
$`\Gamma_1' \delta \Gamma_2' = \bigsqcup_v \Gamma_1' a_v`, the *Hecke operator* on modular symbols
is $`T_D \colon \mathbb{M}_w(\Gamma_2; R) \to \mathbb{M}_w(\Gamma_1; R)`,
$`\{\alpha, \beta\} \otimes P \mapsto \sum_v \{a_v\alpha, a_v\beta\} \otimes (P \mid \operatorname{adj} a_v)`
({forward}`TauCeti.ModularSymbols.heckeSymbol`). It is well defined because right multiplication by
$`\Gamma_2'` permutes the right cosets ({name}`HeckeCoset.heckeSum_comp_of_mem`), and it is
independent of the representatives chosen
({forward (full := TauCeti.ModularSymbols.heckeSymbol_symbol_eq_sum_of_rightCosets)}`heckeSymbol_symbol_eq_sum_of_rightCosets`).
Taking $`\Gamma_1 = \Gamma_2 = \Gamma_1(N)` and the double coset of $`\operatorname{diag}(1, n)`
gives the Hecke operator $`T_n` on $`\mathbb{M}_w(\Gamma_1(N); R)`
({forward}`TauCeti.ModularSymbols.heckeTSymbol`), the operator of the same double coset as $`T_n` on
modular forms. Over $`R = \mathbb{Z}` these are endomorphisms of a finitely generated abelian group,
which is the integrality of the Hecke action that makes the Hecke eigenvalues of cusp forms
algebraic integers once the period pairing is shown to be Hecke-equivariant and injective.

## Main definitions

* {forward}`TauCeti.ModularSymbols.symbolIntRep` at $`R` and $`w`: the action of the integral
  matrices $`\operatorname{intEntries}(2)` on
  $`\operatorname{Div}^0(\mathbb{P}^1(\mathbb{Q})) \otimes_R \operatorname{Sym}^w(R^2)`, extending
  {name}`TauCeti.ModularSymbols.symbolRep`.
* {forward}`TauCeti.ModularSymbols.heckeSymbol` at $`\Gamma_1`, $`\Gamma_2`, $`D` and a proof of
  integrality: the Hecke operator (an $`R`-linear map
  $`\mathbb{M}_w(\Gamma_2; R) \to \mathbb{M}_w(\Gamma_1; R)`) of a double coset $`D` whose
  representative {name}`Quotient.out` of $`D` is an integral matrix.
* {forward}`TauCeti.ModularSymbols.heckeTSymbol` at level $`N` and index $`n`: the Hecke operator
  $`T_n` on $`\mathbb{M}_w(\Gamma_1(N); R)`.

## Main results

* {forward}`TauCeti.ModularSymbols.symbolIntRep_mul_apply`: the action of a product, on an element.
* {forward}`TauCeti.ModularSymbols.mk_symbolIntRep_of_mem`: the image of $`\Gamma_1` acts trivially
  on the classes in $`\mathbb{M}_w(\Gamma_1; R)`.
* {forward}`TauCeti.ModularSymbols.symbolIntRep_mapGL`: on $`\operatorname{SL}(2, \mathbb{Z})` the
  action is {forward_lean (ns := TauCeti.ModularSymbols)}`symbolRep`, and
  {forward}`TauCeti.ModularSymbols.mk_symbolIntRep_eq_of_rightCoset_eq`: the class of
  $`\delta \cdot x` in $`\mathbb{M}_w(\Gamma_1; R)` depends only on the right coset
  $`\Gamma_1' \delta`.
* {forward}`TauCeti.ModularSymbols.heckeSymbol_symbol`: the formula
  $`T_D(\{\alpha, \beta\} \otimes P) = \sum_v \{a_v\alpha, a_v\beta\} \otimes (P \mid \operatorname{adj} a_v)`
  over the chosen representatives, and
  {forward}`TauCeti.ModularSymbols.heckeSymbol_symbol_eq_sum_of_rightCosets`, the same formula over
  any family of representatives of the right cosets.
* {forward}`TauCeti.ModularSymbols.heckeSymbol_one`: the identity double coset acts as the identity,
  and {forward}`TauCeti.ModularSymbols.heckeTSymbol_one`: $`T_1 = 1`.
* {forward}`TauCeti.ModularSymbols.heckeTSymbol_congr`: $`T_n` transported along an equality of
  indices, each carrying its own {name}`NeZero` instance.

## References

* Y. I. Manin, _Parabolic points and zeta functions of modular curves_, Izv. Akad. Nauk SSSR
  Ser. Mat. *36* (1972), 19–66, §2.
* W. Stein, _Modular Forms: A Computational Approach_, Graduate Studies in Mathematics *79*,
  American Mathematical Society, 2007, §8.3.
* {cite "shimura1971"}[G. Shimura, _Introduction to the arithmetic theory of automorphic
  functions_], §3.4 and §8.2.
-/

public section

open DoubleCoset HeckeRing.GL2 HeckeRing.GLn Matrix MulOpposite MvPolynomial Representation
  TensorProduct
open Matrix.SpecialLinearGroup CongruenceSubgroup OnePoint
open scoped MatrixGroups Pointwise

namespace TauCeti.ModularSymbols

variable {R : Type*} [CommRing R] {w : ℕ}

/-! ### The action of integral matrices on
$`\operatorname{Div}^0(\mathbb{P}^1(\mathbb{Q})) \otimes \operatorname{Sym}^w(R^2)` -/

variable (R w) in
/-- *The action of integral matrices on
$`\operatorname{Div}^0(\mathbb{P}^1(\mathbb{Q})) \otimes_R \operatorname{Sym}^w(R^2)`*:
$`\delta \cdot (D \otimes P) = \delta D \otimes (P \mid \operatorname{adj} \delta)`, the Möbius
action on the cusps tensored with the adjugate action on binary forms, as a representation of the
monoid {lean}`intEntries 2` of invertible integral matrices. On $`\operatorname{SL}(2, \mathbb{Z})`
it is {name}`TauCeti.ModularSymbols.symbolRep` ({forward}`symbolIntRep_mapGL`). -/
noncomputable def symbolIntRep :
    Representation R (intEntries 2) (degreeZero R ⊗[R] homogeneousSubmodule (Fin 2) R w) :=
  Representation.tprod ((degreeZeroGLRep R).comp (intEntries 2).subtype)
    ((binaryFormAdjugateRep R w).comp (intMatrix 2))

@[simp]
theorem symbolIntRep_tmul (δ : intEntries 2) (D : degreeZero R)
    (P : homogeneousSubmodule (Fin 2) R w) :
    symbolIntRep R w δ (D ⊗ₜ P) =
      degreeZeroGLRep R δ D ⊗ₜ binaryFormAdjugateRep R w (intMatrix 2 δ) P := by
  simp [symbolIntRep]

/-- On $`\operatorname{SL}(2, \mathbb{Z})` the action of integral matrices is the action
{name}`symbolRep` defining the modular symbols. -/
@[simp]
theorem symbolIntRep_mapGL (γ : SL(2, ℤ)) :
    symbolIntRep R w ⟨mapGL ℚ γ, mapGL_mem_intEntries 2 γ⟩ = symbolRep R w γ := by
  refine TensorProduct.ext' fun D P ↦ ?_
  rw [symbolIntRep_tmul, symbolRep_tmul, degreeZeroRep_apply, intMatrix_mapGL,
    binaryFormAdjugateRep_coe]

/-- The action of a product of integral matrices is the composite of their actions, applied to
an element: $`(a b) \cdot x = a \cdot (b \cdot x)`. -/
theorem symbolIntRep_mul_apply {a b : GL (Fin 2) ℚ} (ha : a ∈ intEntries 2)
    (hb : b ∈ intEntries 2) (x : degreeZero R ⊗[R] homogeneousSubmodule (Fin 2) R w) :
    symbolIntRep R w ⟨a * b, mul_mem ha hb⟩ x =
      symbolIntRep R w ⟨a, ha⟩ (symbolIntRep R w ⟨b, hb⟩ x) := by
  rw [← Submonoid.mk_mul_mk, map_mul, mul_apply_eq_comp]

/-- The class of $`\delta \cdot (([\alpha] - [\beta]) \otimes P)` in $`\mathbb{M}_w(\Gamma; R)` is
the symbol $`\{\delta\alpha, \delta\beta\} \otimes (P \mid \operatorname{adj} \delta)`. -/
theorem mk_symbolIntRep_tmul (Γ : Subgroup SL(2, ℤ)) (δ : intEntries 2) (α β : OnePoint ℚ)
    (P : homogeneousSubmodule (Fin 2) R w) :
    (Coinvariants.mk _ : degreeZero R ⊗[R] homogeneousSubmodule (Fin 2) R w →ₗ[R]
        ModularSymbols R Γ w)
        (symbolIntRep R w δ (divisor R β α ⊗ₜ P)) =
      symbol Γ ((δ : GL (Fin 2) ℚ) • α) ((δ : GL (Fin 2) ℚ) • β)
        (binaryFormRep R w (op (adjugate (intMatrix 2 δ))) P) := by
  rw [symbolIntRep_tmul, symbol_apply, binaryFormAdjugateRep_apply]
  rw [degreeZeroGLRep_divisor]

/-! ### The Hecke operator of a double coset -/

variable (Γ₁ Γ₂ : Subgroup SL(2, ℤ)) {Δ : Submonoid (GL (Fin 2) ℚ)}
  (D : HeckeCoset Δ (Γ₁.map (mapGL ℚ)) (Γ₂.map (mapGL ℚ)))
  (hD : (D.out : GL (Fin 2) ℚ) ∈ intEntries 2)

/-- The projection onto $`\mathbb{M}_w(\Gamma_1; R)` is invariant under the action of
{lean}`Γ₁.map (mapGL ℚ)` through {name}`symbolIntRep`: that action is {name}`symbolRep`, which the
coinvariants kill. -/
theorem mk_comp_symbolIntRep_of_mem {γ : GL (Fin 2) ℚ} (hγ : γ ∈ Γ₁.map (mapGL ℚ)) :
    (Coinvariants.mk _ : degreeZero R ⊗[R] homogeneousSubmodule (Fin 2) R w →ₗ[R]
        ModularSymbols R Γ₁ w) ∘ₗ symbolIntRep R w ⟨γ, map_mapGL_le_intEntries 2 Γ₁ hγ⟩ =
      Coinvariants.mk _ := by
  obtain ⟨g, hg, rfl⟩ := Subgroup.mem_map.mp hγ
  rw [symbolIntRep_mapGL]
  refine LinearMap.ext fun x ↦ ?_
  exact Coinvariants.mk_self_apply _ (⟨g, hg⟩ : Γ₁) x

/-- The class in $`\mathbb{M}_w(\Gamma_1; R)` of $`\gamma \cdot x` is the class of {lean}`x`, for
{lean}`γ` in the image of {lean}`Γ₁`: {name}`mk_comp_symbolIntRep_of_mem` applied to an element. -/
@[simp]
theorem mk_symbolIntRep_of_mem {γ : GL (Fin 2) ℚ} (hγ : γ ∈ Γ₁.map (mapGL ℚ))
    (x : degreeZero R ⊗[R] homogeneousSubmodule (Fin 2) R w) :
    (Coinvariants.mk _ : degreeZero R ⊗[R] homogeneousSubmodule (Fin 2) R w →ₗ[R]
        ModularSymbols R Γ₁ w) (symbolIntRep R w ⟨γ, map_mapGL_le_intEntries 2 Γ₁ hγ⟩ x) =
      Coinvariants.mk _ x :=
  LinearMap.congr_fun (mk_comp_symbolIntRep_of_mem Γ₁ hγ) x

/-- *The class of $`\delta \cdot x` in $`\mathbb{M}_w(\Gamma_1; R)` depends only on the right coset
$`\Gamma_1' \delta`.* If $`\Gamma_1' \delta_1 = \Gamma_1' \delta_2` then
$`\delta_2 = (\delta_2 \delta_1^{-1}) \delta_1` with $`\delta_2 \delta_1^{-1} \in \Gamma_1'` — so
{lean}`δ₂` is integral along with {lean}`δ₁` ({name}`HeckeRing.GLn.mem_intEntries_of_rightCoset_eq`)
— and the coinvariants do not see that factor. -/
theorem mk_symbolIntRep_eq_of_rightCoset_eq {δ₁ δ₂ : GL (Fin 2) ℚ} (h₁ : δ₁ ∈ intEntries 2)
    (h : op δ₁ • (Γ₁.map (mapGL ℚ) : Set (GL (Fin 2) ℚ)) =
      op δ₂ • (Γ₁.map (mapGL ℚ) : Set (GL (Fin 2) ℚ)))
    (x : degreeZero R ⊗[R] homogeneousSubmodule (Fin 2) R w) :
    (Coinvariants.mk _ : degreeZero R ⊗[R] homogeneousSubmodule (Fin 2) R w →ₗ[R]
        ModularSymbols R Γ₁ w) (symbolIntRep R w ⟨δ₁, h₁⟩ x) =
      Coinvariants.mk _ (symbolIntRep R w ⟨δ₂, mem_intEntries_of_rightCoset_eq 2 h₁ h⟩ x) :=
  LinearMap.congr_fun (Representation.comp_eq_of_rightCoset_eq (symbolIntRep R w)
    (map_mapGL_le_intEntries 2 Γ₁) (fun _ hγ ↦ mk_comp_symbolIntRep_of_mem Γ₁ hγ) h₁
    (mem_intEntries_of_rightCoset_eq 2 h₁ h) h) x

variable [Finite (DecompQuotient (Γ₂.map (mapGL ℚ)) (Γ₁.map (mapGL ℚ)) (D.out : GL (Fin 2) ℚ)⁻¹)]

/-- The enumeration {name}`Finset.sum` needs, obtained from the {name}`Finite` assumption by choice
exactly as in {Lean.Doc.module}`TauCeti.NumberTheory.HeckeRing.Representation`, so that the sums
below are the terms {name (full := HeckeCoset.heckeSum_apply)}`heckeSum_apply` produces. It is
{lit}`local` and {lit}`noncomputable`: no declaration in this file depends on which enumeration is
chosen. -/
noncomputable local instance :
    Fintype (DecompQuotient (Γ₂.map (mapGL ℚ)) (Γ₁.map (mapGL ℚ)) (D.out : GL (Fin 2) ℚ)⁻¹) :=
  Fintype.ofFinite _

/-- *The Hecke operator of a double coset on modular symbols.* For
$`D = \Gamma_1' \delta \Gamma_2' = \bigsqcup_v \Gamma_1' a_v` with
$`\Gamma_i' = \operatorname{mapGL}(\Gamma_i)` (under {name}`Matrix.SpecialLinearGroup.mapGL` into
$`\operatorname{GL}(2, \mathbb{Q})`), this is the {lean}`R`-linear map
$`\mathbb{M}_w(\Gamma_2; R) \to \mathbb{M}_w(\Gamma_1; R)` sending $`\{\alpha, \beta\} \otimes P` to
$`\sum_v \{a_v\alpha, a_v\beta\} \otimes (P \mid \operatorname{adj} a_v)`
({forward}`heckeSymbol_symbol`). It is the descent to the {lean}`Γ₂`-coinvariants of the Hecke sum
{name}`HeckeCoset.heckeSum` of {lean}`D` on {name}`symbolIntRep`, and it depends on the double coset
alone, not on the representatives ({forward}`heckeSymbol_symbol_eq_sum_of_rightCosets`).

The hypothesis {lean}`hD` is what lets the representatives act integrally: the chosen {lean}`D.out`
is an integral matrix, and {lean}`Γ₂` consists of them, so every representative does
({name}`DoubleCoset.rightCosetRep_mem`). Nothing is asked of the rest of {lean}`Δ`; for the double
cosets of the modular-forms theory the hypothesis is supplied by {name}`Delta0_le_intEntries`. -/
noncomputable def heckeSymbol : ModularSymbols R Γ₂ w →ₗ[R] ModularSymbols R Γ₁ w :=
  Coinvariants.lift _
    (HeckeCoset.heckeSum D (symbolIntRep R w) hD (map_mapGL_le_intEntries 2 Γ₂)
      (Coinvariants.mk _ : degreeZero R ⊗[R] homogeneousSubmodule (Fin 2) R w →ₗ[R]
        ModularSymbols R Γ₁ w))
    fun γ ↦ by
      have h := HeckeCoset.heckeSum_comp_of_mem D (symbolIntRep R w) hD
        (map_mapGL_le_intEntries 2 Γ₂) (map_mapGL_le_intEntries 2 Γ₁)
        (fun _ hγ ↦ mk_comp_symbolIntRep_of_mem Γ₁ hγ) (Subgroup.mem_map_of_mem
            (mapGL ℚ) γ.property)
      rwa [symbolIntRep_mapGL] at h

/-- On the class of {lean}`x`, the Hecke operator is the Hecke sum {name}`HeckeCoset.heckeSum` of
the double coset on {name}`symbolIntRep`, relative to the projection onto
$`\mathbb{M}_w(\Gamma_1; R)`: the defining equation of {name}`heckeSymbol`, which is a lift out of
the coinvariants. -/
theorem heckeSymbol_mk_eq_heckeSum (x : degreeZero R ⊗[R] homogeneousSubmodule (Fin 2) R w) :
    heckeSymbol Γ₁ Γ₂ D hD (Coinvariants.mk _ x) =
      HeckeCoset.heckeSum D (symbolIntRep R w) hD (map_mapGL_le_intEntries 2 Γ₂)
        (Coinvariants.mk _ : degreeZero R ⊗[R] homogeneousSubmodule (Fin 2) R w →ₗ[R]
          ModularSymbols R Γ₁ w) x :=
  Coinvariants.lift_mk _ _ _ x

/-- The Hecke operator on the class of
$`x \in \operatorname{Div}^0(\mathbb{P}^1(\mathbb{Q})) \otimes \operatorname{Sym}^w(R^2)`: the sum
of the classes of the translates $`a_v \cdot x` over the chosen right-coset representatives. -/
theorem heckeSymbol_mk (x : degreeZero R ⊗[R] homogeneousSubmodule (Fin 2) R w) :
    heckeSymbol Γ₁ Γ₂ D hD (Coinvariants.mk _ x) =
      ∑ v, (Coinvariants.mk _ : degreeZero R ⊗[R] homogeneousSubmodule (Fin 2) R w →ₗ[R]
        ModularSymbols R Γ₁ w)
        (symbolIntRep R w ⟨rightCosetRep D v,
          rightCosetRep_mem D hD (map_mapGL_le_intEntries 2 Γ₂) v⟩ x) := by
  rw [heckeSymbol_mk_eq_heckeSum, HeckeCoset.heckeSum_apply]

/-- *The Hecke operator on a modular symbol*, over the chosen representatives:
$`T_D(\{\alpha, \beta\} \otimes P) = \sum_v \{a_v\alpha, a_v\beta\} \otimes (P \mid \operatorname{adj} a_v)`.
-/
theorem heckeSymbol_symbol (α β : OnePoint ℚ) (P : homogeneousSubmodule (Fin 2) R w) :
    heckeSymbol Γ₁ Γ₂ D hD (symbol Γ₂ α β P) =
      ∑ v, symbol Γ₁ (rightCosetRep D v • α) (rightCosetRep D v • β)
        (binaryFormRep R w (op (adjugate (intMatrix 2 ⟨rightCosetRep D v,
          rightCosetRep_mem D hD (map_mapGL_le_intEntries 2 Γ₂) v⟩))) P) := by
  rw [symbol_apply, heckeSymbol_mk]
  exact Finset.sum_congr rfl fun v _ ↦ mk_symbolIntRep_tmul Γ₁ _ α β P

/-- *The Hecke operator on the class of {lean}`x`, over any family of representatives of the right
cosets.* If the right cosets $`\Gamma_1' a_i` are pairwise distinct and cover $`\Gamma_1'`
{lean}`D.out` $`\Gamma_2'`, and each $`a_i` is the cast of the integral matrix $`A_i`, then
$`T_D[x] = \sum_i [a_i \cdot x]`. -/
theorem heckeSymbol_mk_eq_sum_of_rightCosets {ι : Type*} [Fintype ι] (a : ι → GL (Fin 2) ℚ)
    (ha : ∀ i, a i ∈ intEntries 2)
    (hcover : doubleCoset (D.out : GL (Fin 2) ℚ) (Γ₁.map (mapGL ℚ)) (Γ₂.map (mapGL ℚ)) =
      ⋃ i, op (a i) • (Γ₁.map (mapGL ℚ) : Set (GL (Fin 2) ℚ)))
    (hinj : Function.Injective fun i ↦ op (a i) • (Γ₁.map (mapGL ℚ) : Set (GL (Fin 2) ℚ)))
    (x : degreeZero R ⊗[R] homogeneousSubmodule (Fin 2) R w) :
    heckeSymbol Γ₁ Γ₂ D hD (Coinvariants.mk _ x) =
      ∑ i, (Coinvariants.mk _ : degreeZero R ⊗[R] homogeneousSubmodule (Fin 2) R w →ₗ[R]
        ModularSymbols R Γ₁ w) (symbolIntRep R w ⟨a i, ha i⟩ x) := by
  rw [heckeSymbol_mk_eq_heckeSum, HeckeCoset.heckeSum_eq_sum_of_rightCosets D
    (symbolIntRep R w) hD (map_mapGL_le_intEntries 2 Γ₂) (map_mapGL_le_intEntries 2 Γ₁)
    (fun _ hγ ↦ mk_comp_symbolIntRep_of_mem Γ₁ hγ) a ha hcover hinj, LinearMap.sum_apply]
  rfl

/-- *The Hecke operator on a modular symbol, over any family of representatives of the right
cosets.* If the right cosets $`\Gamma_1' a_i` are pairwise distinct and cover $`\Gamma_1'`
{lean}`D.out` $`\Gamma_2'`, and $`a_i` is the cast of the integral matrix $`A_i`, then
$`T_D(\{\alpha, \beta\} \otimes P) = \sum_i \{a_i\alpha, a_i\beta\} \otimes (P \mid \operatorname{adj} A_i)`.
This is the form in which explicit coset representatives — say the matrices
{forward_lean}`!![1, j; 0, p]` and {forward_lean}`!![p, 0; 0, 1]` for $`T_p` — are read off. -/
theorem heckeSymbol_symbol_eq_sum_of_rightCosets {ι : Type*} [Fintype ι] (a : ι → GL (Fin 2) ℚ)
    (A : ι → Matrix (Fin 2) (Fin 2) ℤ)
    (hA : ∀ i, (a i : Matrix (Fin 2) (Fin 2) ℚ) = (A i).map (Int.cast : ℤ → ℚ))
    (hcover : doubleCoset (D.out : GL (Fin 2) ℚ) (Γ₁.map (mapGL ℚ)) (Γ₂.map (mapGL ℚ)) =
      ⋃ i, op (a i) • (Γ₁.map (mapGL ℚ) : Set (GL (Fin 2) ℚ)))
    (hinj : Function.Injective fun i ↦ op (a i) • (Γ₁.map (mapGL ℚ) : Set (GL (Fin 2) ℚ)))
    (α β : OnePoint ℚ) (P : homogeneousSubmodule (Fin 2) R w) :
    heckeSymbol Γ₁ Γ₂ D hD (symbol Γ₂ α β P) =
      ∑ i, symbol Γ₁ (a i • α) (a i • β) (binaryFormRep R w (op (adjugate (A i))) P) := by
  have ha : ∀ i, a i ∈ intEntries 2 := fun i ↦
    (mem_intEntries 2).mpr ((hasIntEntries_iff 2).mpr ⟨A i, hA i⟩)
  rw [symbol_apply, heckeSymbol_mk_eq_sum_of_rightCosets Γ₁ Γ₂ D hD a ha hcover hinj]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mk_symbolIntRep_tmul Γ₁ ⟨a i, ha i⟩ α β P, (intMatrix_eq_iff 2).mpr (hA i)]

/-- *The identity double coset acts as the identity* on $`\mathbb{M}_w(\Gamma; R)`:
$`\Gamma' \cdot 1 \cdot \Gamma' = \Gamma'` is a single right coset, represented by $`1`. -/
@[simp]
theorem heckeSymbol_one (Γ : Subgroup SL(2, ℤ)) {Δ : Submonoid (GL (Fin 2) ℚ)}
    (hD : ((1 : HeckeCoset Δ (Γ.map (mapGL ℚ)) (Γ.map (mapGL ℚ))).out : GL (Fin 2) ℚ) ∈
      intEntries 2)
    [Finite (DecompQuotient (Γ.map (mapGL ℚ)) (Γ.map (mapGL ℚ))
      ((1 : HeckeCoset Δ (Γ.map (mapGL ℚ)) (Γ.map (mapGL ℚ))).out : GL (Fin 2) ℚ)⁻¹)] :
    heckeSymbol Γ Γ (1 : HeckeCoset Δ (Γ.map (mapGL ℚ)) (Γ.map (mapGL ℚ))) hD =
      (LinearMap.id : ModularSymbols R Γ w →ₗ[R] ModularSymbols R Γ w) := by
  refine Coinvariants.hom_ext (LinearMap.ext fun x ↦ ?_)
  have hcover : doubleCoset ((1 : HeckeCoset Δ (Γ.map (mapGL ℚ)) (Γ.map (mapGL ℚ))).out :
      GL (Fin 2) ℚ) (Γ.map (mapGL ℚ)) (Γ.map (mapGL ℚ)) =
      ⋃ _ : Unit, op (1 : GL (Fin 2) ℚ) • (Γ.map (mapGL ℚ) : Set (GL (Fin 2) ℚ)) := by
    rw [Set.iUnion_const, op_one, one_smul, ← HeckeCoset.rep_def,
      ← HeckeCoset.toSet_eq_doubleCoset_rep, HeckeCoset.toSet_one]
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.id_apply,
    heckeSymbol_mk_eq_sum_of_rightCosets Γ Γ _ hD _ (fun _ ↦ one_mem _) hcover
      (Function.injective_of_subsingleton _), Fintype.sum_unique]
  congr 1
  exact congrArg (fun e ↦ e x) (map_one (symbolIntRep R w))

/-! ### The Hecke operators $`T_n` at level $`\Gamma_1(N)` -/

variable (N : ℕ) [NeZero N]

variable (R w) in
/-- *The Hecke operator $`T_n` on $`\mathbb{M}_w(\Gamma_1(N); R)`*: the operator of the double coset
$`\Gamma_1(N) \cdot \operatorname{diag}(1, n) \cdot \Gamma_1(N)`, the same double coset that defines
$`T_n` on modular forms of level $`\Gamma_1(N)`
({name (scope := "TauCeti.NumberTheory.ModularForms.HeckeSlash.Operators")}`HeckeRing.GL2.heckeTNat`).
The {lean}`NeZero n` binder records that Hecke operators are indexed by positive integers; at
$`n = 0` the double coset would degenerate to $`\Gamma_1(N)` itself. As for
{name (scope := "TauCeti.NumberTheory.ModularForms.HeckeSlash.Operators")}`HeckeRing.GL2.heckeTNat`,
the binder is {lean}`_`-named because only the _statements_ use it: the body is the same operator
either way, and it is the index that is being constrained. -/
noncomputable def heckeTSymbol (n : ℕ) [_hn : NeZero n] :
    Module.End R (ModularSymbols R (Gamma1 N) w) :=
  heckeSymbol (Gamma1 N) (Gamma1 N) (diagCosetGamma1 N n)
    (Delta0_le_intEntries N (diagCosetGamma1 N n).out.property)

/-- The defining equation of {name}`heckeTSymbol`. -/
theorem heckeTSymbol_def (n : ℕ) [NeZero n] :
    heckeTSymbol R w N n =
      heckeSymbol (Gamma1 N) (Gamma1 N) (diagCosetGamma1 N n)
        (Delta0_le_intEntries N (diagCosetGamma1 N n).out.property) := (rfl)

/-- *Transport $`T_n` along an equality of indices.* -/
theorem heckeTSymbol_congr {n m : ℕ} [NeZero n] [NeZero m] (h : n = m) :
    heckeTSymbol R w N n = heckeTSymbol R w N m := by
  subst h
  rfl

/-- The first Hecke operator on modular symbols is the identity. -/
@[simp]
theorem heckeTSymbol_one : heckeTSymbol R w N 1 = 1 := by
  have h : diagCosetGamma1 N 1 = 1 := by
    rw [diagCosetGamma1_def, HeckeCoset.one_def]
    refine congrArg (HeckeCoset.mk _ _) (Subtype.ext ?_)
    exact (congrArg (natDiagGL 2) (funext fun i ↦ by fin_cases i <;> rfl)).trans
      (natDiagGL_one 2)
  rw [heckeTSymbol_def, h, heckeSymbol_one]
  rfl

end TauCeti.ModularSymbols

end
