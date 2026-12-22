/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Colimits
public import TauCeti.Algebra.Category.ModuleCat.DirectedUnion
public import TauCeti.RingTheory.Flat.ProjectiveDimension
import scripts.DocRoles

set_option doc.verso true

/-!
# The projective dimension of a sequential colimit of modules

Let $`F_0 \to F_1 \to F_2 \to \cdots` be a sequence of $`R`-modules, a functor
$`F \colon \mathbb{N} \to \operatorname{ModuleCat}(R)`, with colimit $`M`. Dimension shifting along
the telescope short exact sequence $`0 \to \bigoplus_n F_n \to \bigoplus_n F_n \to M \to 0`
({name}`ModuleCat.shortExact_telescopeShortComplex`) shows that if every $`F_n` has projective
dimension at most $`d`, then $`M` has projective dimension at most $`d + 1`: the direct sum
$`\bigoplus_n F_n` has projective dimension at most $`d`, as coproducts of modules are exact.

The bound is sharp: $`\mathbb{Q}` is the colimit of
$`\mathbb{Z} \to2 \mathbb{Z} \to3 \mathbb{Z} \to4 \cdots` (multiplication by $`n + 2` at the $`n`-th
step) of free $`\mathbb{Z}`-modules but is not projective.

This is how a bound on the projective dimension of modules over the stages of a sequential colimit
of rings leads to a bound over the colimit. Let $`R` be the union of an increasing sequence of
subrings $`S_0 \subseteq S_1 \subseteq \cdots` and flat over each of them. Every $`R`-module $`M` is
the colimit of the base changes $`R \otimes_{S_n} M`
({name}`TauCeti.ModuleCat.isColimitTensorSubringCocone`), and flat base change does not increase
projective dimension. So if $`M` has projective dimension at most $`d` over every $`S_n`, then it
has projective dimension at most $`d + 1` over $`R`. The perfection of a regular ring of
characteristic $`p` is the main example.

## Main declarations

* {forward}`ModuleCat.hasProjectiveDimensionLT_succ_of_isColimit`: the colimit of a sequence of
  modules of projective dimension $`< n` has projective dimension $`< n + 1`.
* {forward}`ModuleCat.hasProjectiveDimensionLT_succ_of_iSup_eq_top`: if $`R` is the union of an
  increasing sequence of subrings over each of which it is flat, and an $`R`-module has projective
  dimension $`< n` over each of these subrings, then it has projective dimension $`< n + 1` over
  $`R`.

## References

* B. Bhatt and P. Scholze, _Projectivity of the Witt vector affine Grassmannian_, Invent. Math.
  209 (2017), proof of Proposition 11.31.
-/

public section

open CategoryTheory Limits DirectSum

universe v u

namespace ModuleCat

variable {R : Type u} [Ring R] (F : ℕ ⥤ ModuleCat.{v} R)

/-- The colimit of a sequence of modules of projective dimension $`< n` has projective dimension
$`< n + 1`. In terms of {name}`HasProjectiveDimensionLE`, a sequential colimit of modules of
projective dimension at most $`d` has projective dimension at most $`d + 1`. -/
theorem hasProjectiveDimensionLT_succ_of_isColimit [EnoughProjectives (ModuleCat.{v} R)]
    {c : Cocone F} (hc : IsColimit c) (n : ℕ) (h : ∀ i, HasProjectiveDimensionLT (F.obj i) n) :
    HasProjectiveDimensionLT c.pt (n + 1) := by
  have hsum (m : ℕ) (hm : n ≤ m) : HasProjectiveDimensionLT (of R (⨁ i, F.obj i)) m :=
    hasProjectiveDimensionLT_of_isColimit_cofan (coproductCoconeIsColimit fun i ↦ F.obj i) m
      fun i ↦ hasProjectiveDimensionLT_of_ge _ n m hm
  have hS := shortExact_telescopeShortComplex F hc
  rw [← telescopeShortComplex_X₃ F c]
  exact hS.hasProjectiveDimensionLT_X₃ n (telescopeShortComplex_X₁ F c ▸ hsum n le_rfl)
    (telescopeShortComplex_X₂ F c ▸ hsum (n + 1) n.le_succ)

end ModuleCat

namespace ModuleCat

open TauCeti.ModuleCat in
/-- If {lean}`R` is the union of an increasing sequence of subrings $`S(k)` over each of which it is
flat, and an {lean}`R`-module {lean}`M` has projective dimension $`< n` over every $`S(k)`, then it
has projective dimension $`< n + 1` over {lean}`R`. In terms of {name}`HasProjectiveDimensionLE`,
global dimension at most $`d` for all the $`S(k)` gives global dimension at most $`d + 1` for
{lean}`R`. -/
theorem hasProjectiveDimensionLT_succ_of_iSup_eq_top {R : Type u} [CommRing R]
    {S : ℕ → Subring R} (hS : Monotone S) (htop : ⨆ k, S k = ⊤) [∀ k, Module.Flat (S k) R]
    {n : ℕ} (M : ModuleCat.{u} R) (h : ∀ k, HasProjectiveDimensionLT (of (S k) M) n) :
    HasProjectiveDimensionLT M (n + 1) := by
  have htop' (r : R) : ∃ k, r ∈ S k :=
    (Subring.mem_iSup_of_directed hS.directed_le).1 (htop ▸ Subring.mem_top r)
  have := hasProjectiveDimensionLT_succ_of_isColimit (tensorSubringFunctor M hS)
    (isColimitTensorSubringCocone htop') n fun k ↦
      tensorSubringFunctor_obj M hS k ▸ hasProjectiveDimensionLT_tensorProduct R M (h k)
  rwa [tensorSubringCocone_pt] at this

end ModuleCat
