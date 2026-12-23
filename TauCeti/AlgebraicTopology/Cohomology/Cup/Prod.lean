/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Mon
public import TauCeti.AlgebraicTopology.Cohomology.GradedCommutativity
import scripts.DocRoles

set_option doc.verso true

/-!
# Cup products of pulled-back classes on a product

Let $`k` be a commutative ring and write $`H^n(Z)` for the singular cohomology of $`Z` with
coefficients in $`k`, with the cup product along $`k \cong k \otimes k`. On a product $`X \times Y`,
write $`pr_1 : X \times Y \longrightarrow X` and $`pr_2 : X \times Y \longrightarrow Y` for the
projections. The classes $`pr_1^* a \smile pr_2^* c` are the cross products $`a \times c`, and they
multiply by the *interchange law*

$`(pr_1^* a \smile pr_2^* c) \smile (pr_1^* a' \smile pr_2^* c') = (-1)^{q p'} pr_1^*(a \smile a') \smile pr_2^*(c \smile c')`

for $`c \in H^q(Y)` and $`a' \in H^{p'}(X)`
({forward}`TopCat.singularCup_fst_snd_singularCup_fst_snd`), the sign coming from moving $`pr_2^* c`
past $`pr_1^* a'` by graded commutativity ({name}`TopCat.singularCup_left_comm_tensorUnit`).

When $`X` is a sphere $`S^{d+1}` and $`a = a'` is the generator $`\theta` of $`H^{d+1}(S^{d+1})`,
every class of $`X \times Y` has the form $`pr_2^* b + pr_1^* a \smile pr_2^* c`
({name (scope := "TauCeti.AlgebraicTopology.Cohomology.Sphere.Product")}`TopCat.singularCohomologyMap_snd_add_singularCup_sphere`),
and $`a \smile a = 0`. For such an $`a` of degree $`p`, the interchange law gives the product
formula ({forward}`TopCat.singularCup_singularCohomologyMap_snd_add_singularCup`)

$`(pr_2^* b + pr_1^* a \smile pr_2^* c) \smile (pr_2^* b' + pr_1^* a \smile pr_2^* c')`
$`= pr_2^*(b \smile b') + pr_1^* a \smile pr_2^*(c \smile b' + (-1)^{p m} b \smile c')`,

where $`b \in H^m(Y)`. In particular the cup product pairs the summand $`pr_2^* H^*(Y)` with the
summand $`pr_1^* a \smile pr_2^* H^*(Y)`, and the second summand is isotropic.

## References

* A. Hatcher, [_Algebraic Topology_](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.2, Theorem 3.11 (graded commutativity) and the cross product formula
  $`(a \times b) \smile (c \times d) = (-1)^{|b| |c|} (a \smile c) \times (b \smile d)`.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

universe w

namespace TopCat

variable {k : Type w} [CommRing k] (X Y : TopCat.{w})

/-- *The interchange law for cross products*: on $`X \times Y`, with coefficients in a commutative
ring {lean}`k`,
$`(pr_1^* a \smile pr_2^* c) \smile (pr_1^* a' \smile pr_2^* c') = (-1)^{q p'} pr_1^*(a \smile a') \smile pr_2^*(c \smile c')`
for $`a \in H^p(X)`, $`c \in H^q(Y)`, $`a' \in H^{p'}(X)` and $`c' \in H^{q'}(Y)`. -/
theorem singularCup_fst_snd_singularCup_fst_snd {p q p' q' m m' r s n : ℕ} (hm : p + q = m)
    (hm' : p' + q' = m') (hn : m + m' = n) (hr : p + p' = r) (hs : q + q' = s) (hrs : r + s = n)
    (a : X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) p)
    (c : Y.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) q)
    (a' : X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) p')
    (c' : Y.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) q') :
    (X ⊗ Y).singularCup k (λ_ _).inv (λ_ _).hom m m' n hn
        ((X ⊗ Y).singularCup k (λ_ _).inv (λ_ _).hom p q m hm
          (TopCat.singularCohomologyMap (fst X Y) p a) (TopCat.singularCohomologyMap (snd X Y) q c))
        ((X ⊗ Y).singularCup k (λ_ _).inv (λ_ _).hom p' q' m' hm'
          (TopCat.singularCohomologyMap (fst X Y) p' a')
          (TopCat.singularCohomologyMap (snd X Y) q' c')) =
      ((-1 : ℤ) ^ (q * p')) • (X ⊗ Y).singularCup k (λ_ _).inv (λ_ _).hom r s n hrs
        (TopCat.singularCohomologyMap (fst X Y) r
          (X.singularCup k (λ_ _).inv (λ_ _).hom p p' r hr a a'))
        (TopCat.singularCohomologyMap (snd X Y) s
          (Y.singularCup k (λ_ _).inv (λ_ _).hom q q' s hs c c')) := by
  -- reassociate, move `pr₂^* c` past `pr₁^* a'` by left commutativity, and reassociate back; the
  -- pairing `λ_ (𝟙_ _)` is associative and commutative, as the multiplication of the monoid `𝟙_ _`
  rw [← singularCup_naturality, ← singularCup_naturality,
    singularCup_assoc_tensorUnit _ k (μ := (λ_ _).hom) (MonObj.mul_assoc _) hm hn rfl (by omega),
    singularCup_left_comm_tensorUnit _ k (μ := (λ_ _).hom) (IsCommMonObj.mul_comm _)
      (MonObj.mul_assoc _) hs (by omega) hm' rfl, map_zsmul,
    ← singularCup_assoc_tensorUnit _ k (μ := (λ_ _).hom) (MonObj.mul_assoc _) hr hrs (by omega)
      (by omega), mul_comm]

variable {X Y}

/-- *Cup products of the classes $`pr_2^* b + pr_1^* a \smile pr_2^* c`*: on $`X \times Y`, with
coefficients in a commutative ring {lean}`k`, let $`a \in H^p(X)` satisfy $`a \smile a = 0`, as the
generator of the top cohomology of a sphere does. For $`b \in H^m(Y)`, $`c \in H^q(Y)`,
$`b' \in H^{m'}(Y)` and $`c' \in H^{q'}(Y)` with $`p + q = m` and $`p + q' = m'`,

$`(pr_2^* b + pr_1^* a \smile pr_2^* c) \smile (pr_2^* b' + pr_1^* a \smile pr_2^* c')`
$`= pr_2^*(b \smile b') + pr_1^* a \smile pr_2^*(c \smile b' + (-1)^{p m} b \smile c')`. -/
theorem singularCup_singularCohomologyMap_snd_add_singularCup {p q q' m m' n s : ℕ}
    (hm : p + q = m) (hm' : p + q' = m') (hn : m + m' = n) (hs : p + s = n)
    (a : X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) p)
    (ha : X.singularCup k (λ_ _).inv (λ_ _).hom p p (p + p) rfl a a = 0)
    (b : Y.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) m)
    (c : Y.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) q)
    (b' : Y.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) m')
    (c' : Y.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) q') :
    (X ⊗ Y).singularCup k (λ_ _).inv (λ_ _).hom m m' n hn
        (TopCat.singularCohomologyMap (snd X Y) m b +
          (X ⊗ Y).singularCup k (λ_ _).inv (λ_ _).hom p q m hm
            (TopCat.singularCohomologyMap (fst X Y) p a)
            (TopCat.singularCohomologyMap (snd X Y) q c))
        (TopCat.singularCohomologyMap (snd X Y) m' b' +
          (X ⊗ Y).singularCup k (λ_ _).inv (λ_ _).hom p q' m' hm'
            (TopCat.singularCohomologyMap (fst X Y) p a)
            (TopCat.singularCohomologyMap (snd X Y) q' c')) =
      TopCat.singularCohomologyMap (snd X Y) n
        (Y.singularCup k (λ_ _).inv (λ_ _).hom m m' n hn b b') +
        (X ⊗ Y).singularCup k (λ_ _).inv (λ_ _).hom p s n hs
          (TopCat.singularCohomologyMap (fst X Y) p a)
          (TopCat.singularCohomologyMap (snd X Y) s
            (Y.singularCup k (λ_ _).inv (λ_ _).hom q m' s (by omega) c b' +
              ((-1 : ℤ) ^ (p * m)) • Y.singularCup k (λ_ _).inv (λ_ _).hom m q' s (by omega)
                b c')) := by
  -- `(pr₁^* a ⌣ pr₂^* c) ⌣ (pr₁^* a ⌣ pr₂^* c')` contains the factor `a ⌣ a = 0`
  have h₁ := singularCup_fst_snd_singularCup_fst_snd X Y hm hm' hn rfl
    (rfl : q + q' = q + q') (by omega) a c a c'
  rw [ha, map_zero, LinearMap.map_zero₂, smul_zero] at h₁
  -- `(pr₁^* a ⌣ pr₂^* c) ⌣ pr₂^* b' = pr₁^* a ⌣ pr₂^* (c ⌣ b')`
  have h₂ := (X ⊗ Y).singularCup_assoc_tensorUnit k (μ := (λ_ _).hom) (MonObj.mul_assoc _) hm hn
    (by omega : q + m' = s) hs
    (TopCat.singularCohomologyMap (fst X Y) p a) (TopCat.singularCohomologyMap (snd X Y) q c)
    (TopCat.singularCohomologyMap (snd X Y) m' b')
  rw [singularCup_naturality] at h₂
  -- `pr₂^* b ⌣ (pr₁^* a ⌣ pr₂^* c') = (-1)^(p m) pr₁^* a ⌣ pr₂^* (b ⌣ c')`
  have h₃ := (X ⊗ Y).singularCup_left_comm_tensorUnit k (μ := (λ_ _).hom) (IsCommMonObj.mul_comm _)
    (MonObj.mul_assoc _) (by omega : m + q' = s) hs hm' hn
    (TopCat.singularCohomologyMap (fst X Y) p a) (TopCat.singularCohomologyMap (snd X Y) m b)
    (TopCat.singularCohomologyMap (snd X Y) q' c')
  rw [singularCup_naturality] at h₃
  simp only [map_add, LinearMap.add_apply, map_zsmul, singularCup_naturality, h₁, ← h₂, h₃]
  abel

end TopCat
