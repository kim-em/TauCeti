/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Twisted.Direct.Cup
public import TauCeti.AlgebraicTopology.Cohomology.Twisted.Direct.Relative
import scripts.DocRoles

set_option doc.verso true

/-!
# Relative cup products of cochains with values in local systems

Let $`(X, A)` be a topological pair, $`L`, $`K` and $`N` local systems of modules over a commutative
ring $`R` on $`X`, and $`\mu : L \otimes K \longrightarrow N` a pairing. The cup product of cochains
with values in local systems ({name}`TauCeti.LocalCoefficientSystem.cupCochain`) pairs the value of
its first factor on the front face of a simplex with the value of its second factor on the back
face. A simplex of $`A` has both faces in $`A`, so the cup product of a cochain vanishing on the
simplices of $`A` with any cochain, in either order, vanishes on the simplices of $`A` again: the
relative cochains $`C^*(X, A; L)` ({name}`TopPair.directCochainComplex`) form a module over the
cochains of $`X` on both sides. On cohomology this gives the relative cup products

$`H^p(X, A; L) \times H^q(X; K) \longrightarrow H^n(X, A; N)` and
$`H^p(X; L) \times H^q(X, A; K) \longrightarrow H^n(X, A; N)`

for $`p + q = n` ({forward}`TopPair.directCup` and {forward}`TopPair.cupDirect`).

* *Absolute cup products.* The map $`H^n(X, A; N) \longrightarrow H^n(X; N)` carries them to the
  absolute cup product ({forward}`TopPair.directCohomologyπ_directCup`,
  {forward}`TopPair.directCohomologyπ_cupDirect`).
* *The same-pair product.* On two relative classes the two products agree,
  $`x \smile \pi(y) = \pi(x) \smile y` ({forward}`TopPair.directCup_directCohomologyπ`), which is
  the cup product $`H^p(X, A; L) \times H^q(X, A; K) \longrightarrow H^n(X, A; N)` of the pair
  ({forward}`TopPair.directCupDirect`).
* *Module laws.* Relative cohomology is a bimodule over the absolute cohomology ring: whenever the
  pairings are associative, the relative products are associative with the absolute cup product on
  either side and with each other ({forward}`TopPair.directCup_assoc`,
  {forward}`TopPair.cupDirect_assoc`, {forward}`TopPair.cupDirect_directCup_assoc`), and the unit
  class acts trivially ({forward}`TopPair.directCup_cohomologyOne`,
  {forward}`TopPair.cohomologyOne_cupDirect`).
* *Coefficients.* They are natural in the local systems, for morphisms compatible with the
  pairings ({forward}`TopPair.directCup_coefficient_naturality`,
  {forward}`TopPair.cupDirect_coefficient_naturality`).
* *The connecting map of the pair.* For $`x \in H^p(A; L|_A)` and $`\beta \in H^q(X; K)`,
  $`\delta(x \smile \beta|_A) = \delta(x) \smile \beta`
  ({forward}`TopPair.directCohomologyδ_cup_cohomologyPullback`), and for $`\alpha \in H^p(X; L)` and
  $`y \in H^q(A; K|_A)`, $`\delta(\alpha|_A \smile y) = (-1)^p \alpha \smile \delta(y)`
  ({forward}`TopPair.directCohomologyδ_cohomologyPullback_cup`), the cup products on $`A` being
  taken for the restricted pairing.

These products with coefficients in local systems complement the constant-coefficient relative cup
products
({name (scope := "TauCeti.AlgebraicTopology.Cohomology.Cup.Relative")}`TopCat.singularRelativeCup`).
Relative cohomology with values in a local system, such as the cohomology $`H^s(C, D; H^t(F; M))` of
a base pair with values in the local system of fibre cohomology of a fibration, is a module over the
absolute cohomology through them.

## Main definitions

* {forward}`TopPair.directCupCochain`, {forward}`TopPair.cupDirectCochain`: the cup products of a
  relative cochain with an absolute one, on the right and on the left.
* {forward}`TopPair.directCup`, {forward}`TopPair.cupDirect`: the relative cup products on
  cohomology.
* {forward}`TopPair.directCupDirect`: the cup product of two relative classes.

## References

* A. Hatcher, _Algebraic Topology_, Section 3.2 (the relative cup products and their compatibility
  with the long exact sequence of a pair) and Section 3.H (local coefficients).
* G. W. Whitehead, _Elements of Homotopy Theory_, GTM 61, Springer, 1978, Chapter VI.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory HomologicalComplex TauCeti TauCeti.LocalCoefficientSystem

universe v w

namespace TopPair

variable {R : Type (max v w)} [CommRing R] (P : TopPair.{v})
  {L K N : LocalCoefficientSystem.{max v w, v, max v w} R P.fst}

section Cochain

variable (μ : L ⊗ K ⟶ N)

/-- The cup product of a relative cochain with any cochain restricts to zero on the subspace. -/
private lemma cupCochain_directCochainComplexι_mem_range (p q n : ℕ) (h : p + q = n)
    (a : (P.directCochainComplex L).X p) (b : (cochainComplex K).X q) :
    cupCochain μ p q n h (((P.directCochainComplexι L).f p).hom a) b ∈
      LinearMap.range ((P.directCochainComplexι N).f n).hom := by
  have ha := (P.exists_directCochainComplexι_f_apply_eq_iff_cochainComplexPullback L p _).1 ⟨a, rfl⟩
  exact (P.exists_directCochainComplexι_f_apply_eq_iff_cochainComplexPullback N n _).2 (by
    rw [cochainComplexPullback_f_cupCochain, ha, map_zero, LinearMap.zero_apply])

/-- The cup product of any cochain with a relative cochain restricts to zero on the subspace. -/
private lemma cupCochain_directCochainComplexι_mem_range' (p q n : ℕ) (h : p + q = n)
    (a : (cochainComplex L).X p) (b : (P.directCochainComplex K).X q) :
    cupCochain μ p q n h a (((P.directCochainComplexι K).f q).hom b) ∈
      LinearMap.range ((P.directCochainComplexι N).f n).hom := by
  have hb := (P.exists_directCochainComplexι_f_apply_eq_iff_cochainComplexPullback K q _).1 ⟨b, rfl⟩
  exact (P.exists_directCochainComplexι_f_apply_eq_iff_cochainComplexPullback N n _).2 (by
    rw [cochainComplexPullback_f_cupCochain, hb, map_zero])

/-- *The cup product of a relative cochain with a cochain of {name}`X`*, as a relative cochain:
$`C^p(X, A; L) \times C^q(X; K) \longrightarrow C^n(X, A; N)` for $`p + q = n`, through
$`\mu : L \otimes K \longrightarrow N`. Its image in the cochains of {name}`X` is the cup product
({forward}`TopPair.directCochainComplexι_f_directCupCochain`). -/
def directCupCochain (p q n : ℕ) (h : p + q = n) :
    (P.directCochainComplex L).X p →ₗ[R] (cochainComplex K).X q →ₗ[R]
      (P.directCochainComplex N).X n :=
  LinearMap.codRestrict₂
    ((cupCochain μ p q n h).compl₁₂ ((P.directCochainComplexι L).f p).hom LinearMap.id)
    ((P.directCochainComplexι N).f n).hom (P.directCochainComplexι_f_injective N n)
    (P.cupCochain_directCochainComplexι_mem_range μ p q n h)

/-- In the cochains of {name}`X`, the relative cup product $`a \smile b` is the cup product. -/
@[simp]
lemma directCochainComplexι_f_directCupCochain (p q n : ℕ) (h : p + q = n)
    (a : (P.directCochainComplex L).X p) (b : (cochainComplex K).X q) :
    ((P.directCochainComplexι N).f n).hom (P.directCupCochain μ p q n h a b) =
      cupCochain μ p q n h (((P.directCochainComplexι L).f p).hom a) b :=
  LinearMap.codRestrict₂_apply _ _ _ _ a b

/-- *The cup product of a cochain of {name}`X` with a relative cochain*, as a relative cochain:
$`C^p(X; L) \times C^q(X, A; K) \longrightarrow C^n(X, A; N)` for $`p + q = n`, through
$`\mu : L \otimes K \longrightarrow N`. Its image in the cochains of {name}`X` is the cup product
({forward}`TopPair.directCochainComplexι_f_cupDirectCochain`). -/
def cupDirectCochain (p q n : ℕ) (h : p + q = n) :
    (cochainComplex L).X p →ₗ[R] (P.directCochainComplex K).X q →ₗ[R]
      (P.directCochainComplex N).X n :=
  LinearMap.codRestrict₂
    ((cupCochain μ p q n h).compl₁₂ LinearMap.id ((P.directCochainComplexι K).f q).hom)
    ((P.directCochainComplexι N).f n).hom (P.directCochainComplexι_f_injective N n)
    (P.cupCochain_directCochainComplexι_mem_range' μ p q n h)

/-- In the cochains of {name}`X`, the relative cup product $`a \smile b` is the cup product. -/
@[simp]
lemma directCochainComplexι_f_cupDirectCochain (p q n : ℕ) (h : p + q = n)
    (a : (cochainComplex L).X p) (b : (P.directCochainComplex K).X q) :
    ((P.directCochainComplexι N).f n).hom (P.cupDirectCochain μ p q n h a b) =
      cupCochain μ p q n h a (((P.directCochainComplexι K).f q).hom b) :=
  LinearMap.codRestrict₂_apply _ _ _ _ a b

/-- *The Leibniz rule for the cup product of a relative cochain with a cochain of {name}`X`*:
$`\delta(a \smile b) = \delta a \smile b + (-1)^p a \smile \delta b` for {lean}`a` of degree
{lean}`p`. -/
theorem d_directCupCochain (p q n : ℕ) (h : p + q = n) (a : (P.directCochainComplex L).X p)
    (b : (cochainComplex K).X q) :
    ((P.directCochainComplex N).d n (n + 1)).hom (P.directCupCochain μ p q n h a b) =
      P.directCupCochain μ (p + 1) q (n + 1) ((Nat.succ_add p q).trans (congrArg Nat.succ h))
          (((P.directCochainComplex L).d p (p + 1)).hom a) b +
        (-1 : ℤ) ^ p • P.directCupCochain μ p (q + 1) (n + 1)
          ((Nat.add_succ p q).trans (congrArg Nat.succ h)) a
          (((cochainComplex K).d q (q + 1)).hom b) := by
  refine P.directCochainComplexι_f_injective N (n + 1) ?_
  -- The inclusion `ι` commutes with the differentials; then use the absolute Leibniz rule.
  simp only [map_add, map_zsmul, directCochainComplexι_f_directCupCochain, ← Hom.comm_apply,
    d_cupCochain]

/-- *The Leibniz rule for the cup product of a cochain of {name}`X` with a relative cochain*:
$`\delta(a \smile b) = \delta a \smile b + (-1)^p a \smile \delta b` for {lean}`a` of degree
{lean}`p`. -/
theorem d_cupDirectCochain (p q n : ℕ) (h : p + q = n) (a : (cochainComplex L).X p)
    (b : (P.directCochainComplex K).X q) :
    ((P.directCochainComplex N).d n (n + 1)).hom (P.cupDirectCochain μ p q n h a b) =
      P.cupDirectCochain μ (p + 1) q (n + 1) ((Nat.succ_add p q).trans (congrArg Nat.succ h))
          (((cochainComplex L).d p (p + 1)).hom a) b +
        (-1 : ℤ) ^ p • P.cupDirectCochain μ p (q + 1) (n + 1)
          ((Nat.add_succ p q).trans (congrArg Nat.succ h)) a
          (((P.directCochainComplex K).d q (q + 1)).hom b) := by
  refine P.directCochainComplexι_f_injective N (n + 1) ?_
  -- The inclusion `ι` commutes with the differentials; then use the absolute Leibniz rule.
  simp only [map_add, map_zsmul, directCochainComplexι_f_cupDirectCochain, ← Hom.comm_apply,
    d_cupCochain]

end Cochain

section Cohomology

variable (μ : L ⊗ K ⟶ N)

/-- *The cup product of a relative class with an absolute class*,
$`H^p(X, A; L) \times H^q(X; K) \longrightarrow H^n(X, A; N)` for $`p + q = n`, through a pairing
$`\mu : L \otimes K \longrightarrow N`: the class of the cup product of representing cocycles
({forward}`TopPair.directCup_homologyπ`). -/
def directCup (p q n : ℕ) (h : p + q = n) :
    P.directCohomology L p →ₗ[R] K.cohomology q →ₗ[R] P.directCohomology N n :=
  TauCeti.CochainComplex.moduleCatHomologyMap₂ (P.directCupCochain μ) (P.d_directCupCochain μ)
    p q n h

/-- *The cup product of an absolute class with a relative class*,
$`H^p(X; L) \times H^q(X, A; K) \longrightarrow H^n(X, A; N)` for $`p + q = n`, through a pairing
$`\mu : L \otimes K \longrightarrow N`: the class of the cup product of representing cocycles
({forward}`TopPair.cupDirect_homologyπ`). -/
def cupDirect (p q n : ℕ) (h : p + q = n) :
    L.cohomology p →ₗ[R] P.directCohomology K q →ₗ[R] P.directCohomology N n :=
  TauCeti.CochainComplex.moduleCatHomologyMap₂ (P.cupDirectCochain μ) (P.d_cupDirectCochain μ)
    p q n h

/-- The cup product of a relative class with an absolute class is the product on cohomology of the
cup product of cochains, so the laws proved for such products apply to it. -/
lemma directCup_eq_moduleCatHomologyMap₂ (p q n : ℕ) (h : p + q = n) :
    P.directCup μ p q n h = TauCeti.CochainComplex.moduleCatHomologyMap₂ (P.directCupCochain μ)
      (P.d_directCupCochain μ) p q n h :=
  (rfl)

/-- The cup product of an absolute class with a relative class is the product on cohomology of the
cup product of cochains, so the laws proved for such products apply to it. -/
lemma cupDirect_eq_moduleCatHomologyMap₂ (p q n : ℕ) (h : p + q = n) :
    P.cupDirect μ p q n h = TauCeti.CochainComplex.moduleCatHomologyMap₂ (P.cupDirectCochain μ)
      (P.d_cupDirectCochain μ) p q n h :=
  (rfl)

/-- The relative cup product of the classes of two cocycles is the class of their cup product. -/
@[simp]
lemma directCup_homologyπ (p q n : ℕ) (h : p + q = n) (a : (P.directCochainComplex L).cycles p)
    (b : (cochainComplex K).cycles q) :
    P.directCup μ p q n h (((P.directCochainComplex L).homologyπ p).hom a)
        (((cochainComplex K).homologyπ q).hom b) =
      ((P.directCochainComplex N).homologyπ n).hom
        (TauCeti.CochainComplex.moduleCatCyclesMap₂ (P.directCupCochain μ)
          (P.d_directCupCochain μ) p q n h a b) :=
  TauCeti.CochainComplex.moduleCatHomologyMap₂_homologyπ _ _ p q n h a b

/-- The relative cup product of the classes of two cocycles is the class of their cup product. -/
@[simp]
lemma cupDirect_homologyπ (p q n : ℕ) (h : p + q = n) (a : (cochainComplex L).cycles p)
    (b : (P.directCochainComplex K).cycles q) :
    P.cupDirect μ p q n h (((cochainComplex L).homologyπ p).hom a)
        (((P.directCochainComplex K).homologyπ q).hom b) =
      ((P.directCochainComplex N).homologyπ n).hom
        (TauCeti.CochainComplex.moduleCatCyclesMap₂ (P.cupDirectCochain μ)
          (P.d_cupDirectCochain μ) p q n h a b) :=
  TauCeti.CochainComplex.moduleCatHomologyMap₂_homologyπ _ _ p q n h a b

/-- *The relative cup product in absolute cohomology*: the image of $`x \smile \beta` under
$`H^n(X, A; N) \longrightarrow H^n(X; N)` is the cup product of the image of {lean}`x` with
{lean}`β`. -/
@[simp]
theorem directCohomologyπ_directCup (p q n : ℕ) (h : p + q = n) (x : P.directCohomology L p)
    (β : K.cohomology q) :
    (P.directCohomologyπ N n).hom (P.directCup μ p q n h x β) =
      cup μ p q n h ((P.directCohomologyπ L p).hom x) β := by
  have := TauCeti.CochainComplex.homologyMap_moduleCatHomologyMap₂ (P.directCupCochain μ)
    (P.d_directCupCochain μ) (cupCochain μ) (d_cupCochain μ) (P.directCochainComplexι L) (𝟙 _)
    (P.directCochainComplexι N)
    (fun p q n h a b ↦ by
      rw [directCochainComplexι_f_directCupCochain, id_f, ModuleCat.id_apply]) p q n h x β
  rwa [homologyMap_id, ModuleCat.id_apply, ← directCup_eq_moduleCatHomologyMap₂,
    ← cup_eq_moduleCatHomologyMap₂] at this

/-- *The relative cup product in absolute cohomology*: the image of $`\alpha \smile y` under
$`H^n(X, A; N) \longrightarrow H^n(X; N)` is the cup product of {lean}`α` with the image of
{lean}`y`. -/
@[simp]
theorem directCohomologyπ_cupDirect (p q n : ℕ) (h : p + q = n) (α : L.cohomology p)
    (y : P.directCohomology K q) :
    (P.directCohomologyπ N n).hom (P.cupDirect μ p q n h α y) =
      cup μ p q n h α ((P.directCohomologyπ K q).hom y) := by
  have := TauCeti.CochainComplex.homologyMap_moduleCatHomologyMap₂ (P.cupDirectCochain μ)
    (P.d_cupDirectCochain μ) (cupCochain μ) (d_cupCochain μ) (𝟙 _) (P.directCochainComplexι K)
    (P.directCochainComplexι N)
    (fun p q n h a b ↦ by
      rw [directCochainComplexι_f_cupDirectCochain, id_f, ModuleCat.id_apply]) p q n h α y
  rwa [homologyMap_id, ModuleCat.id_apply, ← cupDirect_eq_moduleCatHomologyMap₂,
    ← cup_eq_moduleCatHomologyMap₂] at this

/-- *The cup product of two relative classes*: the two relative cup products agree on a pair of
relative classes, $`x \smile \pi(y) = \pi(x) \smile y` in $`H^n(X, A; N)`, where $`\pi` is the map
from relative to absolute cohomology. This is the cup product
$`H^p(X, A; L) \times H^q(X, A; K) \longrightarrow H^n(X, A; N)` of the pair. -/
theorem directCup_directCohomologyπ (p q n : ℕ) (h : p + q = n) (x : P.directCohomology L p)
    (y : P.directCohomology K q) :
    P.directCup μ p q n h x ((P.directCohomologyπ K q).hom y) =
      P.cupDirect μ p q n h ((P.directCohomologyπ L p).hom x) y := by
  obtain ⟨a, rfl⟩ := (P.directCochainComplex L).moduleCat_homologyπ_surjective p x
  obtain ⟨b, rfl⟩ := (P.directCochainComplex K).moduleCat_homologyπ_surjective q y
  rw [moduleCat_homologyMap_homologyπ, moduleCat_homologyMap_homologyπ, directCup_homologyπ,
    cupDirect_homologyπ]
  congr 1
  refine (P.directCochainComplex N).moduleCat_iCycles_injective n
    (P.directCochainComplexι_f_injective N n ?_)
  simp

/-- *The cup product of two relative classes*,
$`H^p(X, A; L) \times H^q(X, A; K) \longrightarrow H^n(X, A; N)` for $`p + q = n`, through a pairing
$`\mu : L \otimes K \longrightarrow N`: the relative cup product $`x \smile \pi(y)`
({forward}`TopPair.directCupDirect_apply_eq_directCup`), which is also $`\pi(x) \smile y`
({forward}`TopPair.directCupDirect_apply_eq_cupDirect`), where $`\pi` is the map from relative to
absolute cohomology. -/
def directCupDirect (p q n : ℕ) (h : p + q = n) :
    P.directCohomology L p →ₗ[R] P.directCohomology K q →ₗ[R] P.directCohomology N n :=
  (P.directCup μ p q n h).compl₂ (P.directCohomologyπ K q).hom

/-- The cup product of two relative classes $`x \smile y` is the relative cup product
$`x \smile \pi(y)`. -/
lemma directCupDirect_apply_eq_directCup (p q n : ℕ) (h : p + q = n)
    (x : P.directCohomology L p) (y : P.directCohomology K q) :
    P.directCupDirect μ p q n h x y = P.directCup μ p q n h x ((P.directCohomologyπ K q).hom y) :=
  (rfl)

/-- The cup product of two relative classes $`x \smile y` is the relative cup product
$`\pi(x) \smile y`. -/
lemma directCupDirect_apply_eq_cupDirect (p q n : ℕ) (h : p + q = n)
    (x : P.directCohomology L p) (y : P.directCohomology K q) :
    P.directCupDirect μ p q n h x y = P.cupDirect μ p q n h ((P.directCohomologyπ L p).hom x) y :=
  P.directCup_directCohomologyπ μ p q n h x y

/-- *The cup product of two relative classes in absolute cohomology*: the image of $`x \smile y`
under $`H^n(X, A; N) \longrightarrow H^n(X; N)` is the cup product of the images of {lean}`x` and
{lean}`y`. -/
@[simp]
theorem directCohomologyπ_directCupDirect (p q n : ℕ) (h : p + q = n)
    (x : P.directCohomology L p) (y : P.directCohomology K q) :
    (P.directCohomologyπ N n).hom (P.directCupDirect μ p q n h x y) =
      cup μ p q n h ((P.directCohomologyπ L p).hom x) ((P.directCohomologyπ K q).hom y) := by
  rw [directCupDirect_apply_eq_directCup, directCohomologyπ_directCup]

end Cohomology

section Coefficients

variable {L' K' N' : LocalCoefficientSystem.{max v w, v, max v w} R P.fst}
  {μ : L ⊗ K ⟶ N} {μ' : L' ⊗ K' ⟶ N'} {η : L ⟶ L'} {θ : K ⟶ K'} {ζ : N ⟶ N'}

/-- *Naturality of the cup product of a relative class with an absolute class in the coefficients*:
for morphisms {lean}`η`, {lean}`θ` and {lean}`ζ` of local systems compatible with the pairings,
$`\mu \gg \zeta = (\eta \otimes \theta) \gg \mu'`, the image under {lean}`ζ` of $`x \smile \beta` is
$`\eta(x) \smile \theta(\beta)`. -/
theorem directCup_coefficient_naturality (hμ : μ ≫ ζ = (η ⊗ₘ θ) ≫ μ') (p q n : ℕ)
    (h : p + q = n) (x : P.directCohomology L p) (β : K.cohomology q) :
    (P.directCohomologyCoefficientMap ζ n).hom (P.directCup μ p q n h x β) =
      P.directCup μ' p q n h ((P.directCohomologyCoefficientMap η p).hom x)
        ((cohomologyCoefficientMap θ q).hom β) := by
  rw [cohomologyCoefficientMap_eq, directCup_eq_moduleCatHomologyMap₂,
    directCup_eq_moduleCatHomologyMap₂]
  refine TauCeti.CochainComplex.homologyMap_moduleCatHomologyMap₂ _ _ _ _ _ _ _
    (fun p q n h a b ↦ P.directCochainComplexι_f_injective N' n ?_) p q n h x β
  rw [directCochainComplexCoefficientMap_f_comp_directCochainComplexι_f_apply,
    directCochainComplexι_f_directCupCochain, directCochainComplexι_f_directCupCochain,
    cochainComplexCoefficientMap_f_cupCochain hμ,
    directCochainComplexCoefficientMap_f_comp_directCochainComplexι_f_apply]

/-- *Naturality of the cup product of an absolute class with a relative class in the coefficients*:
for morphisms {lean}`η`, {lean}`θ` and {lean}`ζ` of local systems compatible with the pairings,
$`\mu \gg \zeta = (\eta \otimes \theta) \gg \mu'`, the image under {lean}`ζ` of $`\alpha \smile y`
is $`\eta(\alpha) \smile \theta(y)`. -/
theorem cupDirect_coefficient_naturality (hμ : μ ≫ ζ = (η ⊗ₘ θ) ≫ μ') (p q n : ℕ)
    (h : p + q = n) (α : L.cohomology p) (y : P.directCohomology K q) :
    (P.directCohomologyCoefficientMap ζ n).hom (P.cupDirect μ p q n h α y) =
      P.cupDirect μ' p q n h ((cohomologyCoefficientMap η p).hom α)
        ((P.directCohomologyCoefficientMap θ q).hom y) := by
  rw [cohomologyCoefficientMap_eq, cupDirect_eq_moduleCatHomologyMap₂,
    cupDirect_eq_moduleCatHomologyMap₂]
  refine TauCeti.CochainComplex.homologyMap_moduleCatHomologyMap₂ _ _ _ _ _ _ _
    (fun p q n h a b ↦ P.directCochainComplexι_f_injective N' n ?_) p q n h α y
  rw [directCochainComplexCoefficientMap_f_comp_directCochainComplexι_f_apply,
    directCochainComplexι_f_cupDirectCochain, directCochainComplexι_f_cupDirectCochain,
    cochainComplexCoefficientMap_f_cupCochain hμ,
    directCochainComplexCoefficientMap_f_comp_directCochainComplexι_f_apply]

/-- *Naturality of the cup product of two relative classes in the coefficients*: for morphisms
{lean}`η`, {lean}`θ` and {lean}`ζ` of local systems compatible with the pairings,
$`\mu \gg \zeta = (\eta \otimes \theta) \gg \mu'`, the image under {lean}`ζ` of $`x \smile y` is
$`\eta(x) \smile \theta(y)`. -/
theorem directCupDirect_coefficient_naturality (hμ : μ ≫ ζ = (η ⊗ₘ θ) ≫ μ') (p q n : ℕ)
    (h : p + q = n) (x : P.directCohomology L p) (y : P.directCohomology K q) :
    (P.directCohomologyCoefficientMap ζ n).hom (P.directCupDirect μ p q n h x y) =
      P.directCupDirect μ' p q n h ((P.directCohomologyCoefficientMap η p).hom x)
        ((P.directCohomologyCoefficientMap θ q).hom y) := by
  rw [directCupDirect_apply_eq_directCup, directCupDirect_apply_eq_directCup,
    P.directCup_coefficient_naturality hμ, ← ModuleCat.comp_apply (P.directCohomologyπ K q),
    ← directCohomologyπ_naturality_coefficient, ModuleCat.comp_apply]

end Coefficients

section Module

variable {J S T : LocalCoefficientSystem.{max v w, v, max v w} R P.fst}

/-- *Associativity of the right action of absolute cohomology on relative cohomology*: for pairings
of local systems with $`(\mu_1 \otimes J) \gg \mu_2 = \alpha \gg (L \otimes \mu_3) \gg \mu_4`,
$`(x \smile_1 \beta) \smile_2 \gamma = x \smile_4 (\beta \smile_3 \gamma)` for a relative class
{lean}`x`. -/
theorem directCup_assoc {μ₁ : L ⊗ K ⟶ N} {μ₂ : N ⊗ J ⟶ S} {μ₃ : K ⊗ J ⟶ T} {μ₄ : L ⊗ T ⟶ S}
    (hμ : (μ₁ ▷ J) ≫ μ₂ = (α_ L K J).hom ≫ (L ◁ μ₃) ≫ μ₄)
    {p q r m l n : ℕ} (h₁ : p + q = m) (h₂ : m + r = n) (h₃ : q + r = l) (h₄ : p + l = n)
    (x : P.directCohomology L p) (β : K.cohomology q) (γ : J.cohomology r) :
    P.directCup μ₂ m r n h₂ (P.directCup μ₁ p q m h₁ x β) γ =
      P.directCup μ₄ p l n h₄ x (cup μ₃ q r l h₃ β γ) := by
  rw [directCup_eq_moduleCatHomologyMap₂, directCup_eq_moduleCatHomologyMap₂,
    directCup_eq_moduleCatHomologyMap₂, cup_eq_moduleCatHomologyMap₂]
  exact TauCeti.CochainComplex.moduleCatHomologyMap₂_assoc _ _ _ _ _ _ _ _ h₁ h₂ h₃ h₄
    (fun a b c ↦ P.directCochainComplexι_f_injective S n (by
      simp only [directCochainComplexι_f_directCupCochain]
      exact cupCochain_assoc hμ h₁ h₂ h₃ h₄ _ _ _)) x β γ

/-- *Associativity of the left action of absolute cohomology on relative cohomology*: for pairings
of local systems with $`(\mu_1 \otimes J) \gg \mu_2 = \alpha \gg (L \otimes \mu_3) \gg \mu_4`,
$`(\alpha \smile_1 \beta) \smile_2 y = \alpha \smile_4 (\beta \smile_3 y)` for a relative class
{lean}`y`. -/
theorem cupDirect_assoc {μ₁ : L ⊗ K ⟶ N} {μ₂ : N ⊗ J ⟶ S} {μ₃ : K ⊗ J ⟶ T} {μ₄ : L ⊗ T ⟶ S}
    (hμ : (μ₁ ▷ J) ≫ μ₂ = (α_ L K J).hom ≫ (L ◁ μ₃) ≫ μ₄)
    {p q r m l n : ℕ} (h₁ : p + q = m) (h₂ : m + r = n) (h₃ : q + r = l) (h₄ : p + l = n)
    (α : L.cohomology p) (β : K.cohomology q) (y : P.directCohomology J r) :
    P.cupDirect μ₂ m r n h₂ (cup μ₁ p q m h₁ α β) y =
      P.cupDirect μ₄ p l n h₄ α (P.cupDirect μ₃ q r l h₃ β y) := by
  rw [cupDirect_eq_moduleCatHomologyMap₂, cupDirect_eq_moduleCatHomologyMap₂,
    cupDirect_eq_moduleCatHomologyMap₂, cup_eq_moduleCatHomologyMap₂]
  exact TauCeti.CochainComplex.moduleCatHomologyMap₂_assoc _ _ _ _ _ _ _ _ h₁ h₂ h₃ h₄
    (fun a b c ↦ P.directCochainComplexι_f_injective S n (by
      simp only [directCochainComplexι_f_cupDirectCochain]
      exact cupCochain_assoc hμ h₁ h₂ h₃ h₄ _ _ _)) α β y

/-- *The two actions of absolute cohomology on relative cohomology commute*: for pairings of local
systems with $`(\mu_1 \otimes J) \gg \mu_2 = \alpha \gg (L \otimes \mu_3) \gg \mu_4`,
$`(\alpha \smile_1 y) \smile_2 \gamma = \alpha \smile_4 (y \smile_3 \gamma)` for a relative class
{lean}`y`. -/
theorem cupDirect_directCup_assoc {μ₁ : L ⊗ K ⟶ N} {μ₂ : N ⊗ J ⟶ S} {μ₃ : K ⊗ J ⟶ T}
    {μ₄ : L ⊗ T ⟶ S} (hμ : (μ₁ ▷ J) ≫ μ₂ = (α_ L K J).hom ≫ (L ◁ μ₃) ≫ μ₄)
    {p q r m l n : ℕ} (h₁ : p + q = m) (h₂ : m + r = n) (h₃ : q + r = l) (h₄ : p + l = n)
    (α : L.cohomology p) (y : P.directCohomology K q) (γ : J.cohomology r) :
    P.directCup μ₂ m r n h₂ (P.cupDirect μ₁ p q m h₁ α y) γ =
      P.cupDirect μ₄ p l n h₄ α (P.directCup μ₃ q r l h₃ y γ) := by
  rw [directCup_eq_moduleCatHomologyMap₂, cupDirect_eq_moduleCatHomologyMap₂,
    cupDirect_eq_moduleCatHomologyMap₂, directCup_eq_moduleCatHomologyMap₂]
  exact TauCeti.CochainComplex.moduleCatHomologyMap₂_assoc _ _ _ _ _ _ _ _ h₁ h₂ h₃ h₄
    (fun a b c ↦ P.directCochainComplexι_f_injective S n (by
      simp only [directCochainComplexι_f_directCupCochain, directCochainComplexι_f_cupDirectCochain]
      exact cupCochain_assoc hμ h₁ h₂ h₃ h₄ _ _ _)) α y γ

/-- *The unit class acts trivially on the right*: $`x \smile 1 = x` for a relative class {lean}`x`
and the right unitor pairing $`L \otimes 𝟙 \longrightarrow L`. -/
theorem directCup_cohomologyOne {p : ℕ} (x : P.directCohomology L p) :
    P.directCup (ρ_ L).hom p 0 p (add_zero p) x (cohomologyOne R P.fst) = x := by
  rw [cohomologyOne_def, directCup_eq_moduleCatHomologyMap₂]
  exact TauCeti.CochainComplex.moduleCatHomologyMap₂_unit_right _ _ _ _
    (fun a ↦ P.directCochainComplexι_f_injective L p (by
      rw [directCochainComplexι_f_directCupCochain, cupCochain_oneCochain])) x

/-- *The unit class acts trivially on the left*: $`1 \smile y = y` for a relative class {lean}`y`
and the left unitor pairing $`𝟙 \otimes K \longrightarrow K`. -/
theorem cohomologyOne_cupDirect {q : ℕ} (y : P.directCohomology K q) :
    P.cupDirect (λ_ K).hom 0 q q (zero_add q) (cohomologyOne R P.fst) y = y := by
  rw [cohomologyOne_def, cupDirect_eq_moduleCatHomologyMap₂]
  exact TauCeti.CochainComplex.moduleCatHomologyMap₂_unit_left _ _ _ _
    (fun b ↦ P.directCochainComplexι_f_injective K q (by
      rw [directCochainComplexι_f_cupDirectCochain, oneCochain_cupCochain])) y

end Module

section Connecting

variable (μ : L ⊗ K ⟶ N)

/-- *The connecting map of the pair and the right action*: for $`x \in H^p(A; L|_A)` and
$`\beta \in H^q(X; K)`, $`\delta(x \smile \beta|_A) = \delta(x) \smile \beta` in
$`H^{n+1}(X, A; N)`, the cup product on $`A` being taken for the restricted pairing. -/
theorem directCohomologyδ_cup_cohomologyPullback (p q n : ℕ) (h : p + q = n)
    (x : (P.subspaceSystem L).cohomology p) (β : K.cohomology q) :
    (P.directCohomologyδ N n (n + 1)).hom
        (cup (pullbackPairing P.map.hom μ) p q n h x ((cohomologyPullback P.map K q).hom β)) =
      P.directCup μ (p + 1) q (n + 1) (by omega) ((P.directCohomologyδ L p (p + 1)).hom x) β := by
  have hL := P.shortExact_directCochainComplexShortComplex L
  -- Represent `δ x` by a relative cocycle `z`, and lift `x` to a cochain `c` of `X` with `d c = z`.
  obtain ⟨z, hz⟩ := (P.directCochainComplex L).moduleCat_homologyπ_surjective (p + 1)
    ((P.directCohomologyδ L p (p + 1)).hom x)
  obtain ⟨c, x', hdc, hc, rfl⟩ := hL.moduleCat_exists_d_eq_of_δ_eq p (p + 1) rfl _ z hz.symm
  obtain ⟨b, rfl⟩ := (cochainComplex K).moduleCat_homologyπ_surjective q β
  rw [← hz, cohomologyPullback_eq, moduleCat_homologyMap_homologyπ, cup_homologyπ,
    directCup_homologyπ]
  -- The cochain `c ⌣ b` lifts `x' ⌣ b|A`, and its coboundary is `d c ⌣ b = z ⌣ b`.
  refine (P.shortExact_directCochainComplexShortComplex N).moduleCat_δ_homologyπ n (n + 1) rfl _
    (cupCochain μ p q n h c ((cochainComplex K).iCycles q b)) ?_ _ ?_
  · simp only [TauCeti.CochainComplex.iCycles_moduleCatCyclesMap₂]
    rw [cochainComplexPullback_f_cupCochain, hc]
    simp
  · simp only [TauCeti.CochainComplex.iCycles_moduleCatCyclesMap₂,
      directCochainComplexι_f_directCupCochain, d_cupCochain]
    rw [hdc]
    simp

/-- *The connecting map of the pair and the left action*: for $`\alpha \in H^p(X; L)` and
$`y \in H^q(A; K|_A)`, $`\delta(\alpha|_A \smile y) = (-1)^p \alpha \smile \delta(y)` in
$`H^{n+1}(X, A; N)`, the cup product on $`A` being taken for the restricted pairing. -/
theorem directCohomologyδ_cohomologyPullback_cup (p q n : ℕ) (h : p + q = n)
    (α : L.cohomology p) (y : (P.subspaceSystem K).cohomology q) :
    (P.directCohomologyδ N n (n + 1)).hom
        (cup (pullbackPairing P.map.hom μ) p q n h ((cohomologyPullback P.map L p).hom α) y) =
      (-1 : ℤ) ^ p •
        P.cupDirect μ p (q + 1) (n + 1) (by omega) α ((P.directCohomologyδ K q (q + 1)).hom y) := by
  have hK := P.shortExact_directCochainComplexShortComplex K
  -- Represent `δ y` by a relative cocycle `z`, and lift `y` to a cochain `c` of `X` with `d c = z`.
  obtain ⟨z, hz⟩ := (P.directCochainComplex K).moduleCat_homologyπ_surjective (q + 1)
    ((P.directCohomologyδ K q (q + 1)).hom y)
  obtain ⟨c, y', hdc, hc, rfl⟩ := hK.moduleCat_exists_d_eq_of_δ_eq q (q + 1) rfl _ z hz.symm
  obtain ⟨a, rfl⟩ := (cochainComplex L).moduleCat_homologyπ_surjective p α
  rw [← hz, cohomologyPullback_eq, moduleCat_homologyMap_homologyπ, cup_homologyπ,
    cupDirect_homologyπ, ← map_zsmul]
  -- The cochain `a ⌣ c` lifts `a|A ⌣ y'`, and its coboundary is `(-1)ᵖ a ⌣ d c = (-1)ᵖ a ⌣ z`.
  refine (P.shortExact_directCochainComplexShortComplex N).moduleCat_δ_homologyπ n (n + 1) rfl _
    (cupCochain μ p q n h ((cochainComplex L).iCycles p a) c) ?_ _ ?_
  · simp only [TauCeti.CochainComplex.iCycles_moduleCatCyclesMap₂]
    rw [cochainComplexPullback_f_cupCochain, hc]
    simp
  · simp only [TauCeti.CochainComplex.iCycles_moduleCatCyclesMap₂, map_zsmul,
      directCochainComplexι_f_cupDirectCochain, d_cupCochain]
    rw [hdc]
    simp

end Connecting

end TopPair
