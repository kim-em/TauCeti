/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Exact
public import TauCeti.Algebra.AlgebraicGroup.Product
import scripts.DocRoles

set_option doc.verso true

/-!
# An extension of affine groups with a regular section is a product of schemes

Let $`1 \to N \to G \to Q \to 1` be a short exact sequence of affine groups over a commutative ring
$`R`, given on coordinate Hopf algebras by $`p : O(Q) \longrightarrow O(G)` and
$`i : O(G) \longrightarrow O(N)` ({name}`TauCeti.CommHopfAlgCat.IsShortExact`). A _regular section_
of $`G \to Q` is a morphism of the underlying affine schemes $`Q \to G` that is a right inverse of
the quotient map; on coordinate algebras it is an algebra map $`s` from $`O(G)` to $`O(Q)`, an
$`R`-algebra homomorphism, with $`s \circ p = id`. It need not be a group homomorphism.

Such a section trivializes the $`N`-torsor $`G \to Q`: the morphism of schemes

```
N × Q → G,   (n, g) ↦ n · s(g)
```

is an isomorphism, with inverse $`e \mapsto (e \cdot s(\pi(e))^{-1}, \pi(e))`, where
$`\pi : G \to Q` is the quotient map. On coordinate algebras it is the algebra map
$`(i \otimes s) \circ \Delta : O(G) \to O(N) \otimes O(Q)`,
{forward}`TauCeti.CommHopfAlgCat.sectionProductAlgHom`, and this file proves that it is bijective.
It is an isomorphism of schemes only: the group law of $`G` corresponds to a multiplication on
$`N \times Q` twisted by the conjugation action of $`Q` on $`N` and by the factor set of the
section.

The proof is on points over every commutative $`R`-algebra $`A`, followed by the Yoneda lemma. If
$`n \cdot s(g) = n' \cdot s(g')`, applying $`\pi` gives $`g = g'`, and then $`n = n'` because
$`N(A) \to G(A)` is injective. Given $`e \in G(A)`, the point $`e \cdot s(\pi(e))^{-1}` lies in the
kernel of $`\pi`, which is the image of $`N(A)`.

## Main declarations

* {forward}`TauCeti.CommHopfAlgCat.sectionProductAlgHom`: the coordinate map of
  $`(n, g) \mapsto n \cdot s(g)`.
* {forward}`TauCeti.CommHopfAlgCat.toConv_productMap_comp_sectionProductAlgHom`: its effect on
  points.
* {forward}`TauCeti.CommHopfAlgCat.IsShortExact.sectionProductPointsEquiv`: the bijection
  $`N(A) \times Q(A) \simeq G(A)`, $`(n, g) \mapsto n \cdot s(g)`, for every commutative algebra
  $`A`; the coordinates of a point $`e` of $`G` are $`e \cdot s(\pi(e))^{-1}` and $`\pi(e)`
  ({forward (full := TauCeti.CommHopfAlgCat.IsShortExact.mapDomain_sectionProductPointsEquiv_symm_apply_fst)}`mapDomain_sectionProductPointsEquiv_symm_apply_fst`,
  {forward (full := TauCeti.CommHopfAlgCat.IsShortExact.sectionProductPointsEquiv_symm_apply_snd)}`sectionProductPointsEquiv_symm_apply_snd`),
  and the bijection is natural in $`A`
  ({forward (full := TauCeti.CommHopfAlgCat.IsShortExact.mapValue_sectionProductPointsEquiv)}`mapValue_sectionProductPointsEquiv`).
* {forward}`TauCeti.CommHopfAlgCat.IsShortExact.sectionProductAlgEquiv`: *the isomorphism of
  coordinate algebras $`O(G) \simeq O(N) \otimes O(Q)`.* It induces the bijection above on points
  ({forward (full := TauCeti.CommHopfAlgCat.IsShortExact.sectionProductPointsEquiv_pointsMulEquiv)}`sectionProductPointsEquiv_pointsMulEquiv`,
  {forward (full := TauCeti.CommHopfAlgCat.IsShortExact.pointsMulEquiv_toConv_comp_sectionProductAlgEquiv_symm)}`pointsMulEquiv_toConv_comp_sectionProductAlgEquiv_symm`).

## References

* J. S. Milne, _Algebraic Groups_ (2017), §2.e (torsors) and §§15.9–15.10.
* G. McNinch, _Levi decompositions of a linear algebraic group_, Transform. Groups 15 (2010),
  §§2.2–2.3.
-/

public section

open WithConv
open scoped TensorProduct

namespace TauCeti.CommHopfAlgCat

universe u v w

variable {R : Type u} [CommRing R] {Q G N : _root_.CommHopfAlgCat.{v} R}

/-- The coordinate map of the morphism of schemes $`N \times Q \to G`,
$`(n, g) \mapsto n \cdot s(g)`, attached to a closed subgroup $`N \subseteq G` with coordinate map
{lean}`i` and a morphism of schemes $`Q \to G` with coordinate map {lean}`s`: the composite
$`(i \otimes s) \circ \Delta` of the comultiplication of $`O(G)` with $`i \otimes s`. -/
noncomputable def sectionProductAlgHom (i : G ⟶ N) (s : G →ₐ[R] Q) : G →ₐ[R] N ⊗[R] Q :=
  (Algebra.TensorProduct.map i.hom.toAlgHom s).comp (Bialgebra.comulAlgHom R G)

/-- The coordinate map of $`(n, g) \mapsto n \cdot s(g)` is $`(i \otimes s) \circ \Delta`. -/
theorem sectionProductAlgHom_def (i : G ⟶ N) (s : G →ₐ[R] Q) :
    sectionProductAlgHom i s =
      (Algebra.TensorProduct.map i.hom.toAlgHom s).comp (Bialgebra.comulAlgHom R G) := by
  unfold sectionProductAlgHom
  rfl

section Points

variable {A : Type w} [CommSemiring A] [Algebra R A]

/-- On points, the morphism with coordinate map {lean}`sectionProductAlgHom i s` sends a pair
$`(n, g)` of a point of {lean}`N` and a point of {lean}`Q` to the product $`n \cdot s(g)` in the
group of points of {lean}`G`. -/
theorem toConv_productMap_comp_sectionProductAlgHom (i : G ⟶ N) (s : G →ₐ[R] Q)
    (n : N →ₐ[R] A) (g : Q →ₐ[R] A) :
    toConv ((Algebra.TensorProduct.productMap n g).comp (sectionProductAlgHom i s)) =
      BialgHom.mapDomain i.hom (toConv n) * toConv (g.comp s) := by
  simp only [AlgHom.convMul_def, sectionProductAlgHom_def,
    Algebra.TensorProduct.productMap_eq_comp_map, BialgHom.mapDomain_apply,
    Algebra.TensorProduct.map_comp, AlgHom.comp_assoc]

/-- On points, the morphism with coordinate map {lean}`sectionProductAlgHom i s` sends a point
{lean}`f` of $`N \times Q` to the product of its first coordinate with the section at its second
coordinate. -/
theorem toConv_comp_sectionProductAlgHom (i : G ⟶ N) (s : G →ₐ[R] Q) (f : N ⊗[R] Q →ₐ[R] A) :
    toConv (f.comp (sectionProductAlgHom i s)) =
      BialgHom.mapDomain i.hom (toConv (f.comp Algebra.TensorProduct.includeLeft)) *
        toConv ((f.comp Algebra.TensorProduct.includeRight).comp s) := by
  rw [← toConv_productMap_comp_sectionProductAlgHom,
    AlgHom.productMap_comp_includeLeft_includeRight]

/-- A regular section of a morphism of affine groups $`G \to Q`, with coordinate map {lean}`p`, is a
section on points. -/
theorem mapDomain_hom_toConv_comp {p : Q ⟶ G} (s : G →ₐ[R] Q)
    (hs : s.comp p.hom.toAlgHom = AlgHom.id R Q) (g : Q →ₐ[R] A) :
    BialgHom.mapDomain p.hom (toConv (g.comp s)) = toConv g := by
  rw [BialgHom.mapDomain_apply, ofConv_toConv, AlgHom.comp_assoc, hs, AlgHom.comp_id]

end Points

namespace IsShortExact

variable {p : Q ⟶ G} {i : G ⟶ N} (h : IsShortExact p i) (s : G →ₐ[R] Q)
  (hs : s.comp p.hom.toAlgHom = AlgHom.id R Q)

section Points

variable {A : Type w} [CommRing A] [Algebra R A]

include h hs in
/-- For a short exact sequence $`1 \to N \to G \to Q \to 1` with a regular section {lean}`s`, the
map $`N(A) \times Q(A) \to G(A)`, $`(n, g) \mapsto n \cdot s(g)`, is bijective for every commutative
algebra {lean}`A`. -/
theorem bijective_mapDomain_mul_toConv_comp :
    Function.Bijective fun q : WithConv (N →ₐ[R] A) × WithConv (Q →ₐ[R] A) ↦
      BialgHom.mapDomain i.hom q.1 * toConv (q.2.ofConv.comp s) := by
  constructor
  · rintro ⟨n, g⟩ ⟨n', g'⟩ heq
    have heq' : BialgHom.mapDomain i.hom n * toConv (g.ofConv.comp s) =
        BialgHom.mapDomain i.hom n' * toConv (g'.ofConv.comp s) := heq
    -- Applying the quotient map recovers the second coordinate.
    have hg := congrArg (BialgHom.mapDomain p.hom) heq'
    simp only [map_mul, h.mapDomain_hom_mapDomain_hom_eq_one, one_mul,
      mapDomain_hom_toConv_comp s hs, toConv_ofConv] at hg
    -- The first coordinates then agree, since `N(A) → G(A)` is injective.
    rw [hg, mul_left_inj] at heq'
    rw [BialgHom.mapDomain_injective_of_surjective i.hom h.surjective heq', hg]
  · intro e
    -- The point `e · s(π(e))⁻¹` lies in the kernel of the quotient map, so it comes from `N`.
    have hker : e * (toConv ((BialgHom.mapDomain p.hom e).ofConv.comp s))⁻¹ ∈
        (BialgHom.mapDomain (A := A) p.hom).ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, mapDomain_hom_toConv_comp s hs, toConv_ofConv,
        mul_inv_cancel]
    obtain ⟨n, hn⟩ : ∃ n : WithConv (N →ₐ[R] A), BialgHom.mapDomain i.hom n =
        e * (toConv ((BialgHom.mapDomain p.hom e).ofConv.comp s))⁻¹ :=
      (h.ker_mapPointsFunctor_app_eq_range (CommAlgCat.of R A)).le hker
    exact ⟨(n, BialgHom.mapDomain p.hom e), by simp only [hn, inv_mul_cancel_right]⟩

variable (A) in
/-- *An extension with a regular section is a product on points.* For a short exact sequence
$`1 \to N \to G \to Q \to 1` with a regular section {lean}`s`, the points of {lean}`G` over a
commutative algebra {lean}`A` are the pairs of a point $`n` of {lean}`N` and a point $`g` of
{lean}`Q`, through $`(n, g) \mapsto n \cdot s(g)`. This is a bijection of sets, not of groups. -/
noncomputable def sectionProductPointsEquiv :
    WithConv (N →ₐ[R] A) × WithConv (Q →ₐ[R] A) ≃ WithConv (G →ₐ[R] A) :=
  Equiv.ofBijective _ (h.bijective_mapDomain_mul_toConv_comp s hs)

/-- The point with coordinates $`(n, g)` is the product $`n \cdot s(g)`. -/
@[simp]
theorem sectionProductPointsEquiv_apply (q : WithConv (N →ₐ[R] A) × WithConv (Q →ₐ[R] A)) :
    h.sectionProductPointsEquiv s hs A q =
      BialgHom.mapDomain i.hom q.1 * toConv (q.2.ofConv.comp s) := (rfl)

/-- The {lean}`Q`-coordinate of a point of {lean}`G` is its image under the quotient map. -/
@[simp]
theorem sectionProductPointsEquiv_symm_apply_snd (e : WithConv (G →ₐ[R] A)) :
    ((h.sectionProductPointsEquiv s hs A).symm e).2 = BialgHom.mapDomain p.hom e := by
  have he := congrArg (BialgHom.mapDomain p.hom)
    ((h.sectionProductPointsEquiv s hs A).apply_symm_apply e)
  rw [sectionProductPointsEquiv_apply, map_mul, h.mapDomain_hom_mapDomain_hom_eq_one, one_mul,
    mapDomain_hom_toConv_comp s hs, toConv_ofConv] at he
  exact he

/-- The {lean}`N`-coordinate of a point {lean}`e` of {lean}`G` is $`e \cdot s(\pi(e))^{-1}`, where
$`\pi` is the quotient map. -/
theorem mapDomain_sectionProductPointsEquiv_symm_apply_fst (e : WithConv (G →ₐ[R] A)) :
    BialgHom.mapDomain i.hom ((h.sectionProductPointsEquiv s hs A).symm e).1 =
      e * (toConv ((BialgHom.mapDomain p.hom e).ofConv.comp s))⁻¹ := by
  have he := (h.sectionProductPointsEquiv s hs A).apply_symm_apply e
  rw [sectionProductPointsEquiv_apply, sectionProductPointsEquiv_symm_apply_snd] at he
  rw [eq_mul_inv_iff_mul_eq, he]

/-- The identification of the points of {lean}`G` with pairs of points of {lean}`N` and {lean}`Q` is
natural in the value algebra. -/
theorem mapValue_sectionProductPointsEquiv {B : Type*} [CommRing B] [Algebra R B]
    (φ : A →ₐ[R] B) (q : WithConv (N →ₐ[R] A) × WithConv (Q →ₐ[R] A)) :
    AlgHom.mapValue φ (h.sectionProductPointsEquiv s hs A q) =
      h.sectionProductPointsEquiv s hs B (AlgHom.mapValue φ q.1, AlgHom.mapValue φ q.2) := by
  simp only [sectionProductPointsEquiv_apply, map_mul, BialgHom.mapDomain_mapValue_apply]
  simp only [AlgHom.mapValue_apply, ofConv_toConv, AlgHom.comp_assoc]

/-- The identification of points $`(n, g) \mapsto n \cdot s(g)` is induced by the morphism of
schemes $`N \times Q \to G` with coordinate map {lean}`sectionProductAlgHom i s`. -/
theorem sectionProductPointsEquiv_pointsMulEquiv (f : WithConv (N ⊗[R] Q →ₐ[R] A)) :
    h.sectionProductPointsEquiv s hs A (AffineGroup.Product.pointsMulEquiv f) =
      toConv (f.ofConv.comp (sectionProductAlgHom i s)) := by
  simp only [toConv_comp_sectionProductAlgHom, sectionProductPointsEquiv_apply,
    AffineGroup.Product.pointsMulEquiv_apply, BialgHom.mapDomain_apply,
    Bialgebra.TensorProduct.includeLeft_toAlgHom, Bialgebra.TensorProduct.includeRight_toAlgHom]

end Points

include h hs in
/-- The coordinate map of $`N \times Q \to G`, $`(n, g) \mapsto n \cdot s(g)`, is bijective when
{lean}`s` is a regular section of a short exact sequence $`1 \to N \to G \to Q \to 1`. -/
theorem sectionProductAlgHom_bijective : Function.Bijective (sectionProductAlgHom i s) := by
  -- The Yoneda lemma: precomposition is bijective on points with values in every algebra, and it
  -- is used for the algebras `O(G)` and `O(N) ⊗ O(Q)`.
  have hbij (A : Type v) [CommRing A] [Algebra R A] :
      Function.Bijective fun f : N ⊗[R] Q →ₐ[R] A ↦ f.comp (sectionProductAlgHom i s) := by
    have hfun : (fun f : N ⊗[R] Q →ₐ[R] A ↦ f.comp (sectionProductAlgHom i s)) =
        ofConv ∘ h.sectionProductPointsEquiv s hs A ∘ AffineGroup.Product.pointsMulEquiv ∘
          toConv :=
      funext fun f ↦
        congrArg ofConv (h.sectionProductPointsEquiv_pointsMulEquiv s hs (toConv f)).symm
    rw [hfun]
    exact ofConv_bijective.comp (((h.sectionProductPointsEquiv s hs A).bijective.comp
      AffineGroup.Product.pointsMulEquiv.bijective).comp toConv_bijective)
  obtain ⟨ψ, hψ : ψ.comp (sectionProductAlgHom i s) = AlgHom.id R G⟩ :=
    (hbij G).2 (AlgHom.id R G)
  have hψ' : (sectionProductAlgHom i s).comp ψ = AlgHom.id R (N ⊗[R] Q) :=
    (hbij (N ⊗[R] Q)).1 <| by
      simp only [AlgHom.comp_assoc, hψ, AlgHom.comp_id, AlgHom.id_comp]
  exact Function.bijective_iff_has_inverse.mpr
    ⟨ψ, fun x ↦ DFunLike.congr_fun hψ x, fun y ↦ DFunLike.congr_fun hψ' y⟩

/-- *An extension of affine groups with a regular section is a product of schemes.* For a short
exact sequence $`1 \to N \to G \to Q \to 1` and a regular section {lean}`s` of $`G \to Q`, the
morphism of schemes $`N \times Q \to G`, $`(n, g) \mapsto n \cdot s(g)`, is an isomorphism: on
coordinate algebras, $`(i \otimes s) \circ \Delta : O(G) \to O(N) \otimes O(Q)` is an isomorphism of
algebras. It is not compatible with the group structures unless {lean}`s` is a homomorphism
commuting with {lean}`N`. -/
noncomputable def sectionProductAlgEquiv : G ≃ₐ[R] N ⊗[R] Q :=
  AlgEquiv.ofBijective (sectionProductAlgHom i s) (h.sectionProductAlgHom_bijective s hs)

/-- The isomorphism $`O(G) \simeq O(N) \otimes O(Q)` is the coordinate map of
$`(n, g) \mapsto n \cdot s(g)`. -/
@[simp]
theorem sectionProductAlgEquiv_apply (x : G) :
    h.sectionProductAlgEquiv s hs x = sectionProductAlgHom i s x := (rfl)

/-- The isomorphism $`O(G) \simeq O(N) \otimes O(Q)`, as an algebra map, is the coordinate map of
$`(n, g) \mapsto n \cdot s(g)`. -/
@[simp]
theorem toAlgHom_sectionProductAlgEquiv :
    (h.sectionProductAlgEquiv s hs).toAlgHom = sectionProductAlgHom i s := (rfl)

include h hs in
/-- The second coordinate of $`n \cdot s(g)` is $`g`: the coordinate map of
$`(n, g) \mapsto n \cdot s(g)` sends a function pulled back from the quotient {lean}`Q` to the same
function of the second coordinate. -/
theorem sectionProductAlgHom_comp_hom :
    (sectionProductAlgHom i s).comp p.hom.toAlgHom = Algebra.TensorProduct.includeRight := by
  have hid := toConv_comp_sectionProductAlgHom i s (AlgHom.id R (N ⊗[R] Q))
  rw [AlgHom.id_comp, AlgHom.id_comp, AlgHom.id_comp] at hid
  have hp := congrArg (BialgHom.mapDomain p.hom) hid
  rw [map_mul, h.mapDomain_hom_mapDomain_hom_eq_one, one_mul, mapDomain_hom_toConv_comp s hs,
    BialgHom.mapDomain_apply, ofConv_toConv] at hp
  exact toConv_injective hp

include h hs in
/-- The coordinate map of $`(n, g) \mapsto n \cdot s(g)` sends a function {lean}`x` pulled back from
the quotient to $`1 \otimes x`. -/
theorem sectionProductAlgHom_hom_apply (x : Q) :
    sectionProductAlgHom i s (p.hom x) = 1 ⊗ₜ[R] x :=
  DFunLike.congr_fun (h.sectionProductAlgHom_comp_hom s hs) x

/-- The inverse of the isomorphism $`O(G) \simeq O(N) \otimes O(Q)` sends $`1 \otimes x` to the
pullback of {lean}`x` along the quotient map: the {lean}`Q`-coordinate of a point of {lean}`G` is
its image in {lean}`Q`. -/
@[simp]
theorem sectionProductAlgEquiv_symm_one_tmul (x : Q) :
    (h.sectionProductAlgEquiv s hs).symm (1 ⊗ₜ[R] x) = p.hom x := by
  rw [AlgEquiv.symm_apply_eq, sectionProductAlgEquiv_apply, h.sectionProductAlgHom_hom_apply s hs]

/-- The inverse isomorphism of schemes $`G \to N \times Q` sends a point of {lean}`G` to its
coordinates $`(e \cdot s(\pi(e))^{-1}, \pi(e))` with respect to the section. -/
theorem pointsMulEquiv_toConv_comp_sectionProductAlgEquiv_symm {A : Type w} [CommRing A]
    [Algebra R A] (e : WithConv (G →ₐ[R] A)) :
    AffineGroup.Product.pointsMulEquiv
        (toConv (e.ofConv.comp (h.sectionProductAlgEquiv s hs).symm.toAlgHom)) =
      (h.sectionProductPointsEquiv s hs A).symm e := by
  rw [Equiv.eq_symm_apply, sectionProductPointsEquiv_pointsMulEquiv, ofConv_toConv]
  exact WithConv.ofConv_injective <| AlgHom.ext fun x ↦
    congrArg e.ofConv ((h.sectionProductAlgEquiv s hs).symm_apply_apply x)

end IsShortExact

end TauCeti.CommHopfAlgCat
