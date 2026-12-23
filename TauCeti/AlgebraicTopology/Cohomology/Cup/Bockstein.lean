/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Bockstein
public import TauCeti.AlgebraicTopology.Cohomology.Cup.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Bockstein homomorphisms and the cup product

Let $`0 \longrightarrow M_1 \longrightarrow M_2 \longrightarrow M_3 \longrightarrow 0` and
$`0 \longrightarrow N_1 \longrightarrow N_2 \longrightarrow N_3 \longrightarrow 0` be short exact
sequences of coefficients, with Bockstein homomorphisms $`\beta`
({name}`TopCat.singularCohomologyBockstein`), and let $`\mu : M_2 \otimes N_2 \longrightarrow L` be
a pairing whose restriction to $`M_1 \otimes N_2` factors through a pairing
$`\mu_{13} : M_1 \otimes N_3 \longrightarrow L` and whose restriction to $`M_2 \otimes N_1` factors
through a pairing $`\mu_{31} : M_3 \otimes N_1 \longrightarrow L`. Let $`R`, $`S` be projective
objects and $`T` any object, with a map $`u : T \longrightarrow R \otimes S`. Then for every space
$`X`, $`a \in H^p(X; R, M_3)` and $`b \in H^q(X; S, N_3)`,

$`\beta a \smile b = (-1)^{p + 1} \cdot a \smile \beta b`   in $`H^{p + q + 1}(X; T, L)`,

both cup products being taken along the Alexander–Whitney diagonal
{name}`TopCat.alexanderWhitneyDiagonal` of $`X` along $`u`, the left one with $`\mu_{13}` and the
right one with $`\mu_{31}` ({forward}`TopCat.singularCup_singularCohomologyBockstein_eq_zsmul`).
This holds on every space: lifting $`a` and $`b` to cochains $`\varphi` and $`\psi` with values in
$`M_2` and $`N_2`, the cochain $`\varphi \smile \psi` has coboundary a cocycle representing
$`\beta a \smile b + (-1)^p a \smile \beta b`, by the Leibniz rule. The algebraic statement, for the
cup product of the cochains of chain complexes along any diagonal, is
{name}`TauCeti.ChainComplex.cup_δ_eq_zsmul`.

For the sequence
$`0 \longrightarrow \mathbb{Z} \longrightarrow \mathbb{Q} \longrightarrow \mathbb{Q}/\mathbb{Z} \longrightarrow 0`
taken twice, with $`R = S = T = \mathbb{1}` the unit object, $`u = \lambda_{\mathbb{1}}^{-1}` the
inverse unitor, $`\mu` the multiplication of $`\mathbb{Q}` followed by the projection to
$`\mathbb{Q}/\mathbb{Z}`, and $`\mu_{13}`, $`\mu_{31}` the actions of $`\mathbb{Z}` on
$`\mathbb{Q}/\mathbb{Z}`, this is the mixed-coefficient Bockstein identity
$`a \cup \beta b = (-1)^{p + 1} \beta a \cup b` of Conway–Friedl–Herrmann. Together with the graded
commutativity of the cup product, it determines the symmetry sign of the torsion linking form of a
closed oriented manifold, which is defined through Bockstein lifts to $`\mathbb{Q}/\mathbb{Z}`.

When the pairings take values in a third short exact sequence
$`0 \longrightarrow L_1 \longrightarrow L_2 \longrightarrow L_3 \longrightarrow 0`, with
$`\mu : M_2 \otimes N_2 \longrightarrow L_2` inducing
$`\mu_{33} : M_3 \otimes N_3 \longrightarrow L_3` on the quotients and mapping $`M_1 \otimes N_2`
and $`M_2 \otimes N_1` into $`L_1` through $`\mu_{13}` and $`\mu_{31}`, and with $`T` also
projective, the Bockstein homomorphism is a graded derivation of the cup product
({forward}`TopCat.singularCohomologyBockstein_singularCup`):

$`\beta(a \smile b) = \beta a \smile b + (-1)^p \cdot a \smile \beta b` in
$`H^{p + q + 1}(X; T, L_1)`.

For example, for a ring $`\Lambda` and an ideal $`I` with $`I^2 = 0`, such as
$`2\mathbb{Z}/4\mathbb{Z} \subseteq \mathbb{Z}/4\mathbb{Z}`, the sequence
$`0 \longrightarrow I \longrightarrow \Lambda \longrightarrow \Lambda / I \longrightarrow 0` taken
three times, with the multiplication of $`\Lambda` and the products it induces, satisfies these
hypotheses.

## Main results

* {forward}`TopCat.singularCup_singularCohomologyBockstein_eq_zsmul`:
  $`\beta a \smile b = (-1)^{p + 1} \cdot a \smile \beta b`.
* {forward}`TopCat.singularCohomologyBockstein_singularCup`:
  $`\beta(a \smile b) = \beta a \smile b + (-1)^p \cdot a \smile \beta b`.

## References

* A. Conway, S. Friedl and G. Herrmann, _Linking forms revisited_, Pure Appl. Math. Q. 12 (2016),
  Lemma 2.6.
* A. Hatcher, [_Algebraic Topology_](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.E (Bockstein homomorphisms) and Section 3.2, Lemma 3.6 (the coboundary of a cup
  product).
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory

universe w v u

namespace TopCat

variable {C : Type u} [Category.{v} C] [Abelian C] [HasCoproducts.{w} C] [MonoidalCategory C]
  [MonoidalPreadditive C] {R S T : C} [Projective R] [Projective S]

/-- *The Bockstein homomorphisms and the cup product.* For short exact sequences of coefficients
{lean}`M` and {lean}`N` and compatible pairings $`\mu : M_2 \otimes N_2 \longrightarrow L`,
$`\mu_{13} : M_1 \otimes N_3 \longrightarrow L` and $`\mu_{31} : M_3 \otimes N_1 \longrightarrow L`,
the Bockstein homomorphisms satisfy, for $`a \in H^p(X; R, M_3)` and $`b \in H^q(X; S, N_3)`,

$`\beta a \smile b = (-1)^{p + 1} \cdot a \smile \beta b`   in $`H^{p + q + 1}(X; T, L)`,

both cup products being taken along the Alexander–Whitney diagonal
{lean}`X.alexanderWhitneyDiagonal u` of $`u : T \longrightarrow R \otimes S`, the left one with
{lean}`μ₁₃` and the right one with {lean}`μ₃₁`. -/
theorem singularCup_singularCohomologyBockstein_eq_zsmul (X : TopCat.{w}) (k : Type*) [CommRing k]
    [Linear k C] [MonoidalLinear k C] (u : T ⟶ R ⊗ S) {M N : ShortComplex C} (hM : M.ShortExact)
    (hN : N.ShortExact) {L : C} (μ : M.X₂ ⊗ N.X₂ ⟶ L) (μ₁₃ : M.X₁ ⊗ N.X₃ ⟶ L)
    (μ₃₁ : M.X₃ ⊗ N.X₁ ⟶ L) (hμ₁₃ : (M.f ▷ N.X₂) ≫ μ = (M.X₁ ◁ N.g) ≫ μ₁₃)
    (hμ₃₁ : (M.X₂ ◁ N.f) ≫ μ = (M.g ▷ N.X₁) ≫ μ₃₁) (p q p' q' n : ℕ) (hp : p + 1 = p')
    (hq : q + 1 = q') (h₁ : p' + q = n) (h₂ : p + q' = n) (a : X.singularCohomology R k M.X₃ p)
    (b : X.singularCohomology S k N.X₃ q) :
    X.singularCup k u μ₁₃ p' q n h₁ (X.singularCohomologyBockstein R k hM p p' hp a) b =
      ((-1 : ℤ) ^ (p + 1)) •
        X.singularCup k u μ₃₁ p q' n h₂ a (X.singularCohomologyBockstein S k hN q q' hq b) := by
  rw [TauCeti.singularCup_def, TauCeti.singularCup_def,
    singularCohomologyBockstein_eq_δ R k X hM p p' hp,
    singularCohomologyBockstein_eq_δ S k X hN q q' hq]
  exact TauCeti.ChainComplex.cup_δ_eq_zsmul (X.alexanderWhitneyDiagonal u) hM hN μ μ₁₃ μ₃₁
    hμ₁₃ hμ₃₁ p q p' q' n hp hq h₁ h₂ a b

/-- *The Bockstein homomorphism is a derivation of the cup product.* Let {lean}`R`, {lean}`S` and
{lean}`T` be projective objects with a map $`u : T \longrightarrow R \otimes S`. Let
$`0 \longrightarrow M_1 \longrightarrow M_2 \longrightarrow M_3 \longrightarrow 0`,
$`0 \longrightarrow N_1 \longrightarrow N_2 \longrightarrow N_3 \longrightarrow 0` and
$`0 \longrightarrow L_1 \longrightarrow L_2 \longrightarrow L_3 \longrightarrow 0` be short exact
sequences of coefficients, with Bockstein homomorphisms $`\beta`, and let
$`\mu : M_2 \otimes N_2 \longrightarrow L_2` be a pairing which induces
$`\mu_{33} : M_3 \otimes N_3 \longrightarrow L_3` on the quotients and whose restrictions to
$`M_1 \otimes N_2` and $`M_2 \otimes N_1` factor through
$`\mu_{13} : M_1 \otimes N_3 \longrightarrow L_1` and
$`\mu_{31} : M_3 \otimes N_1 \longrightarrow L_1` followed by $`L_1 \longrightarrow L_2`. Then for
$`a \in H^p(X; R, M_3)` and $`b \in H^q(X; S, N_3)`,

$`\beta(a \smile b) = \beta a \smile b + (-1)^p \cdot a \smile \beta b` in
$`H^{p + q + 1}(X; T, L_1)`,

the cup products being taken along the Alexander–Whitney diagonal
{lean}`X.alexanderWhitneyDiagonal u` with the pairings {lean}`μ₃₃`, {lean}`μ₁₃` and {lean}`μ₃₁`. -/
theorem singularCohomologyBockstein_singularCup [Projective T] (X : TopCat.{w}) (k : Type*)
    [CommRing k] [Linear k C] [MonoidalLinear k C] (u : T ⟶ R ⊗ S) {M N L : ShortComplex C}
    (hM : M.ShortExact) (hN : N.ShortExact) (hL : L.ShortExact) (μ : M.X₂ ⊗ N.X₂ ⟶ L.X₂)
    (μ₃₃ : M.X₃ ⊗ N.X₃ ⟶ L.X₃) (μ₁₃ : M.X₁ ⊗ N.X₃ ⟶ L.X₁) (μ₃₁ : M.X₃ ⊗ N.X₁ ⟶ L.X₁)
    (hμ₃₃ : μ ≫ L.g = (M.g ⊗ₘ N.g) ≫ μ₃₃) (hμ₁₃ : (M.f ▷ N.X₂) ≫ μ = (M.X₁ ◁ N.g) ≫ μ₁₃ ≫ L.f)
    (hμ₃₁ : (M.X₂ ◁ N.f) ≫ μ = (M.g ▷ N.X₁) ≫ μ₃₁ ≫ L.f) (p q n : ℕ) (h : p + q = n)
    (a : X.singularCohomology R k M.X₃ p) (b : X.singularCohomology S k N.X₃ q) :
    X.singularCohomologyBockstein T k hL n (n + 1) rfl (X.singularCup k u μ₃₃ p q n h a b) =
      X.singularCup k u μ₁₃ (p + 1) q (n + 1) (by omega)
          (X.singularCohomologyBockstein R k hM p (p + 1) rfl a) b +
        ((-1 : ℤ) ^ p) • X.singularCup k u μ₃₁ p (q + 1) (n + 1) (by omega) a
          (X.singularCohomologyBockstein S k hN q (q + 1) rfl b) := by
  rw [TauCeti.singularCup_def, TauCeti.singularCup_def, TauCeti.singularCup_def,
    singularCohomologyBockstein_eq_δ R k X hM p (p + 1),
    singularCohomologyBockstein_eq_δ S k X hN q (q + 1),
    singularCohomologyBockstein_eq_δ T k X hL n (n + 1)]
  exact TauCeti.ChainComplex.δ_cup (X.alexanderWhitneyDiagonal u) hM hN hL μ μ₃₃ μ₁₃ μ₃₁ hμ₃₃
    hμ₁₃ hμ₃₁ p q n h a b

end TopCat
