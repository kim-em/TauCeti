/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MonoidAlgebra.Lift
public import TauCeti.Algebra.MonoidAlgebra.Basic
public import TauCeti.RingTheory.DeltaRing.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The $`\delta`-structure on a monoid algebra

Let $`A` be a $`\delta`-ring and $`M` a commutative monoid. The monoid algebra $`A[M]` carries a
$`\delta`-structure with
$`\delta(\operatorname{single}(m, a)) = \operatorname{single}(m^p, \delta(a))`; equivalently, the
coefficient inclusion $`A \to A[M]` is a $`\delta`-map and $`\delta(\operatorname{of}(m)) = 0` for
every $`m \in M`. Its Frobenius sends $`\sum a_m m` to $`\sum \varphi(a_m) m^p`, so on the monoid it
is the $`p`-th power map. For $`A = \mathbb{Z}_p` this is the $`\delta`-structure on
$`\mathbb{Z}_p[M]` underlying the rank-one $`\delta_{\log}`-ring $`(\mathbb{Z}_p[M], M)` of
logarithmic prismatic cohomology.

The formula $`\delta(\operatorname{single}(m, a)) = \operatorname{single}(m^p, \delta(a))`
determines the $`\delta`-structure, because $`\delta (x + y) - \delta x - \delta y` is a universal
polynomial in $`x` and $`y`; no hypothesis on $`A` is needed for this uniqueness
({forward}`TauCeti.DeltaRing.eq_of_forall_delta_single`). The map $`x \mapsto \sum \varphi(a_m) m^p`
is a Frobenius lift for every $`\delta`-ring $`A`
({forward}`TauCeti.DeltaRing.isFrobeniusLift_monoidAlgebra`), and when $`p` is a nonzerodivisor on
$`A` it is the Frobenius of a $`\delta`-structure on $`A[M]`
({forward}`TauCeti.DeltaRing.monoidAlgebra`), constructed through
{name}`TauCeti.DeltaRing.ofFrobeniusLift`.

Most results are stated for an arbitrary $`\delta`-structure on $`A[M]` satisfying the monomial
formula, so they apply to any construction of it.

## Main definitions

* {forward}`TauCeti.DeltaRing.monoidAlgebra`: the $`\delta`-structure on $`A[M]` for a
  $`\delta`-ring $`A` on which $`p` is a nonzerodivisor.
* {forward}`TauCeti.DeltaRing.monoidAlgebraLiftEquiv`: the universal property; $`\delta`-maps
  $`A[M] \to B` correspond to pairs of a $`\delta`-map $`A \to B` and a monoid map $`g` from $`M` to
  $`B` with $`\delta \circ g = 0`.

## Main results

* {forward}`TauCeti.DeltaRing.isFrobeniusLift_monoidAlgebra`:
  $`\sum a_m m \mapsto \sum \varphi(a_m) m^p` lifts Frobenius.
* {forward}`TauCeti.DeltaRing.ext_monoidAlgebra`: $`\delta`-structures on $`A[M]` agreeing on
  monomials agree; in particular the monomial formula determines the $`\delta`-structure
  ({forward}`TauCeti.DeltaRing.eq_of_forall_delta_single`).
* {forward}`TauCeti.DeltaRing.forall_delta_single_iff`: the monomial formula holds exactly when
  $`A \to A[M]` is a $`\delta`-map and $`\delta` kills $`M`.
* {forward}`TauCeti.DeltaRing.frobenius_monoidAlgebra`: the Frobenius of $`A[M]`.
* {forward}`TauCeti.DeltaRing.isDeltaMap_liftNCRingHom`,
  {forward}`TauCeti.DeltaRing.isDeltaMap_mapRingHom` and
  {forward}`TauCeti.DeltaRing.isDeltaMap_mapDomainRingHom`: the induced ring maps are
  $`\delta`-maps.

## References

* B. Bhatt and P. Scholze, _Prisms and prismatic cohomology_, Ann. of Math. 196 (2022), §2.1.
* T. Koshikawa, _Logarithmic prismatic cohomology I_, §2 (the monoid-algebra
  $`\delta_{\log}`-rings).
-/

public section

open MonoidAlgebra

namespace TauCeti

namespace DeltaRing

variable {p : ℕ} {A M : Type*} [CommRing A] [CommMonoid M]

section FrobeniusLift

variable [Fact p.Prime] [DeltaRing p A]

/-- On a monomial, $`\sum a_m m \mapsto \sum \varphi(a_m) m^p` differs from the {lean}`p`-th power
map by $`p \cdot \operatorname{single}(m^p, \delta(a))`. -/
private theorem mapDomainRingHom_comp_mapRingHom_frobenius_single_sub_pow (m : M) (a : A) :
    (mapDomainRingHom A (powMonoidHom p : M →* M)).comp (mapRingHom M (frobenius p A))
        (single m a) - single m a ^ p = p * single (m ^ p) (delta p a) := by
  simp [frobenius_apply, natCast_def, single_mul_single, mapDomain_add]

variable (p A M) in
/-- For every $`\delta`-ring {lean}`A`, the ring endomorphism of $`A[M]` sending $`\sum a_m m` to
$`\sum \varphi(a_m) m^p` lifts Frobenius modulo {lean}`p`. -/
theorem isFrobeniusLift_monoidAlgebra :
    IsFrobeniusLift p
      ((mapDomainRingHom A (powMonoidHom p : M →* M)).comp (mapRingHom M (frobenius p A))) := by
  refine ⟨fun x => ?_⟩
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp [zero_pow (Fact.out : p.Prime).ne_zero]
  | add x y hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    refine ⟨a + b + addCorrection p x y, ?_⟩
    rw [map_add]
    linear_combination ha + hb - natCast_mul_addCorrection (p := p) x y
  | single m a =>
    exact ⟨single (m ^ p) (delta p a),
      mapDomainRingHom_comp_mapRingHom_frobenius_single_sub_pow m a⟩

end FrobeniusLift

section Characterization

/-- Two $`\delta`-structures on a monoid algebra that agree on the monomials
$`\operatorname{single}(m, a)` agree. -/
theorem ext_monoidAlgebra {δ₁ δ₂ : DeltaRing p A[M]}
    (h : ∀ m a, δ₁.delta (single m a) = δ₂.delta (single m a)) : δ₁ = δ₂ := by
  refine DeltaRing.ext (funext fun x => ?_)
  induction x using MonoidAlgebra.induction_linear with
  | zero => rw [@delta_zero p _ _ δ₁, @delta_zero p _ _ δ₂]
  | add x y hx hy => rw [@delta_add p _ _ δ₁, @delta_add p _ _ δ₂, hx, hy]
  | single m a => exact h m a

/-- A ring homomorphism out of a monoid algebra is a $`\delta`-map as soon as it commutes with
$`\delta` on the monomials $`\operatorname{single}(m, a)`. -/
theorem isDeltaMap_iff_forall_single [DeltaRing p A[M]] {B : Type*} [CommRing B] [DeltaRing p B]
    (f : A[M] →+* B) :
    IsDeltaMap p f ↔ ∀ m a, f (delta p (single m a)) = delta p (f (single m a)) := by
  refine ⟨fun hf m a => hf.map_delta _, fun h => ⟨fun x => ?_⟩⟩
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp [delta_add, hx, hy]
  | single m a => exact h m a

variable [DeltaRing p A] [DeltaRing p A[M]]

/-- A $`\delta`-structure on $`A[M]` satisfies
$`\delta(\operatorname{single}(m, a)) = \operatorname{single}(m^p, \delta(a))` exactly when the
coefficient inclusion $`A \to A[M]` is a $`\delta`-map and $`\delta` vanishes on the monoid
{lean}`M`. -/
theorem forall_delta_single_iff :
    (∀ (m : M) (a : A), delta p (single m a) = single (m ^ p) (delta p a)) ↔
      IsDeltaMap p (singleOneRingHom : A →+* A[M]) ∧ ∀ m, delta p (of A M m) = 0 := by
  refine ⟨fun h => ⟨⟨fun a => ?_⟩, fun m => ?_⟩, fun ⟨hC, hM⟩ m a => ?_⟩
  · simp [h]
  · simp [h]
  · have hs : single m a = singleOneRingHom a * of A M m := by simp [single_mul_single]
    rw [hs, delta_mul, hM, ← hC.map_delta]
    simp [single_mul_single]

variable (hδ : ∀ (m : M) (a : A), delta p (single m a) = single (m ^ p) (delta p a))
include hδ

/-- The coefficient inclusion $`A \to A[M]` is a $`\delta`-map. -/
theorem isDeltaMap_singleOneRingHom : IsDeltaMap p (singleOneRingHom : A →+* A[M]) :=
  ((forall_delta_single_iff).mp hδ).1

/-- $`\delta` vanishes on the image of the monoid. -/
theorem delta_monoidAlgebra_of (m : M) : delta p (of A M m) = 0 :=
  ((forall_delta_single_iff).mp hδ).2 m

variable [Fact p.Prime]

/-- The Frobenius of $`A[M]` on monomials:
$`\varphi(\operatorname{single}(m, a)) = \operatorname{single}(m^p, \varphi(a))`. -/
theorem frobenius_monoidAlgebra_single (m : M) (a : A) :
    frobenius p A[M] (single m a) = single (m ^ p) (frobenius p A a) := by
  simp [frobenius_apply, hδ, natCast_def, single_mul_single, single_add]

/-- The Frobenius of $`A[M]` is the {lean}`p`-th power map on the monoid:
$`\varphi(\operatorname{of}(m)) = \operatorname{of}(m^p)`.
-/
theorem frobenius_monoidAlgebra_of (m : M) : frobenius p A[M] (of A M m) = of A M (m ^ p) := by
  simp [frobenius_monoidAlgebra_single hδ]

/-- The Frobenius of $`A[M]` sends $`\sum a_m m` to $`\sum \varphi(a_m) m^p`. -/
theorem frobenius_monoidAlgebra :
    frobenius p A[M] =
      (mapDomainRingHom A (powMonoidHom p : M →* M)).comp (mapRingHom M (frobenius p A)) :=
  ringHom_ext (fun a => by simp [frobenius_monoidAlgebra_single hδ])
    fun m => by simp [frobenius_monoidAlgebra_single hδ]

end Characterization

/-- If $`\delta`-structures on $`A[M]` satisfy
$`\delta(\operatorname{single}(m, a)) = \operatorname{single}(m^p, \delta(a))`, then they are equal.
No hypothesis on {lean}`A` is needed. -/
theorem eq_of_forall_delta_single [DeltaRing p A] {δ₁ δ₂ : DeltaRing p A[M]}
    (h₁ : ∀ (m : M) (a : A), δ₁.delta (single m a) = single (m ^ p) (delta p a))
    (h₂ : ∀ (m : M) (a : A), δ₂.delta (single m a) = single (m ^ p) (delta p a)) : δ₁ = δ₂ :=
  ext_monoidAlgebra fun m a => (h₁ m a).trans (h₂ m a).symm

section UniversalProperty

variable {B : Type*} [CommRing B] [DeltaRing p A] [DeltaRing p A[M]] [DeltaRing p B]
  (hδ : ∀ (m : M) (a : A), delta p (single m a) = single (m ^ p) (delta p a))
include hδ

/-- The ring map $`A[M] \to B` induced by a $`\delta`-map $`f : A \to B` and a monoid map
{lean}`g : M →* B` with $`\delta(g(m)) = 0` for all $`m` is a $`\delta`-map. -/
theorem isDeltaMap_liftNCRingHom {f : A →+* B} (hf : IsDeltaMap p f) {g : M →* B}
    (hg : ∀ m, delta p (g m) = 0) :
    IsDeltaMap p (liftNCRingHom f g fun _ _ => .all _ _) := by
  refine (isDeltaMap_iff_forall_single _).mpr fun m a => ?_
  rw [hδ, liftNCRingHom_single, liftNCRingHom_single, delta_mul, hg, hf.map_delta, map_pow]
  ring

/-- A $`\delta`-map out of $`A[M]` sends every element of the monoid to an element with
$`\delta = 0`. -/
theorem IsDeltaMap.delta_apply_monoidAlgebra_of {F : A[M] →+* B} (hF : IsDeltaMap p F) (m : M) :
    delta p (F (of A M m)) = 0 := by
  rw [← hF.map_delta, delta_monoidAlgebra_of hδ, map_zero]

variable (p A M B) in
/-- The universal property of the $`\delta`-ring $`A[M]`: $`\delta`-maps $`A[M] \to B` correspond to
pairs of a $`\delta`-map $`A \to B` and a monoid map {lean}`M →* B` landing in the elements with
$`\delta = 0`. -/
noncomputable def monoidAlgebraLiftEquiv :
    {F : A[M] →+* B // IsDeltaMap p F} ≃
      {f : A →+* B // IsDeltaMap p f} × {g : M →* B // ∀ m, delta p (g m) = 0} where
  toFun F := (⟨F.val.comp singleOneRingHom, F.property.comp (isDeltaMap_singleOneRingHom hδ)⟩,
    ⟨(F.val : A[M] →* B).comp (of A M), F.property.delta_apply_monoidAlgebra_of hδ⟩)
  invFun fg := ⟨liftNCRingHom fg.1.val fg.2.val fun _ _ => .all _ _,
    isDeltaMap_liftNCRingHom hδ fg.1.property fg.2.property⟩
  left_inv F := Subtype.ext <| ringHom_ext (fun a => by simp [← one_def])
    fun m => by simp [← one_def]
  right_inv fg := by ext <;> simp

/-- The $`\delta`-map $`A \to B` attached to a $`\delta`-map $`F : A[M] \to B` is its restriction to
the coefficients. -/
@[simp]
theorem coe_monoidAlgebraLiftEquiv_apply_fst (F : {F : A[M] →+* B // IsDeltaMap p F}) :
    ((monoidAlgebraLiftEquiv p A M B hδ F).1 : A →+* B) = F.val.comp singleOneRingHom :=
  (rfl)

/-- The monoid map {lean}`M →* B` attached to a $`\delta`-map $`F : A[M] \to B` is its restriction
to the monoid. -/
@[simp]
theorem coe_monoidAlgebraLiftEquiv_apply_snd (F : {F : A[M] →+* B // IsDeltaMap p F}) :
    ((monoidAlgebraLiftEquiv p A M B hδ F).2 : M →* B) = (F.val : A[M] →* B).comp (of A M) :=
  (rfl)

/-- The $`\delta`-map attached to a pair $`(f, g)` is $`\operatorname{liftNCRingHom}(f, g)`. -/
@[simp]
theorem coe_monoidAlgebraLiftEquiv_symm_apply
    (fg : {f : A →+* B // IsDeltaMap p f} × {g : M →* B // ∀ m, delta p (g m) = 0}) :
    ((monoidAlgebraLiftEquiv p A M B hδ).symm fg : A[M] →+* B) =
      liftNCRingHom fg.1.val fg.2.val fun _ _ => .all _ _ :=
  (rfl)

end UniversalProperty

section Functoriality

variable {B N : Type*} [CommRing B] [CommMonoid N] [DeltaRing p A] [DeltaRing p B]

/-- A $`\delta`-map of coefficient rings induces a $`\delta`-map of monoid algebras. -/
theorem isDeltaMap_mapRingHom [DeltaRing p A[M]] [DeltaRing p B[M]]
    (hA : ∀ (m : M) (a : A), delta p (single m a) = single (m ^ p) (delta p a))
    (hB : ∀ (m : M) (b : B), delta p (single m b) = single (m ^ p) (delta p b))
    {f : A →+* B} (hf : IsDeltaMap p f) : IsDeltaMap p (mapRingHom M f) := by
  refine (isDeltaMap_iff_forall_single _).mpr fun m a => ?_
  rw [hA, mapRingHom_single, mapRingHom_single, hB, hf.map_delta]

/-- A monoid map induces a $`\delta`-map of monoid algebras. -/
theorem isDeltaMap_mapDomainRingHom [DeltaRing p A[M]] [DeltaRing p A[N]]
    (hM : ∀ (m : M) (a : A), delta p (single m a) = single (m ^ p) (delta p a))
    (hN : ∀ (n : N) (a : A), delta p (single n a) = single (n ^ p) (delta p a))
    (g : M →* N) : IsDeltaMap p (mapDomainRingHom A g) := by
  refine (isDeltaMap_iff_forall_single _).mpr fun m a => ?_
  simp [hM, hN]

end Functoriality

section Construction

variable [Fact p.Prime] [DeltaRing p A]

variable (M) in
/-- The $`\delta`-structure on the monoid algebra $`A[M]` of a $`\delta`-ring {lean}`A` on which
{lean}`p` is a nonzerodivisor: its Frobenius sends $`\sum a_m m` to $`\sum \varphi(a_m) m^p`, and
$`\delta(\operatorname{single}(m, a)) = \operatorname{single}(m^p, \delta(a))`
({forward}`delta_single_monoidAlgebra`). -/
@[instance_reducible]
noncomputable def monoidAlgebra (hA : IsRegular (p : A)) : DeltaRing p A[M] :=
  ofFrobeniusLift (MonoidAlgebra.isRegular_natCast_iff.mpr hA) _
    (isFrobeniusLift_monoidAlgebra p A M)

/-- The $`\delta`-structure {lean}`monoidAlgebra M hA` satisfies
$`\delta(\operatorname{single}(m, a)) = \operatorname{single}(m^p, \delta(a))`. -/
theorem delta_single_monoidAlgebra (hA : IsRegular (p : A)) (m : M) (a : A) :
    @delta p _ _ (monoidAlgebra M hA) (single m a) = single (m ^ p) (delta p a) := by
  apply (MonoidAlgebra.isRegular_natCast_iff (M := M) |>.mpr hA).left
  dsimp only
  rw [natCast_mul_delta_ofFrobeniusLift]
  exact mapDomainRingHom_comp_mapRingHom_frobenius_single_sub_pow m a

end Construction

end DeltaRing

end TauCeti
