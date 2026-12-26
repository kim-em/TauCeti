/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DeltaRing.Free
public import TauCeti.RingTheory.DeltaRing.TensorProduct
import scripts.DocRoles

set_option doc.verso true

/-!
# Free $`\delta`-algebras over a $`\delta`-ring

Fix a prime $`p`, a $`\delta`-ring $`B` and a type $`S`. The free $`\delta`-$`B`-algebra on $`S` is
$`B \otimes_{\mathbb{Z}} \operatorname{FreeDeltaRing}(p, S) = B[x_{s,n} \mid s \in S, n \in \mathbb{N}]`,
with the tensor product $`\delta`-structure ({name}`TauCeti.DeltaRing.tensorProduct`), so that
$`b \mapsto b \otimes 1` is a $`\delta`-map and $`\delta x_{s,n} = x_{s,n+1}`. It is free on $`S`
among $`\delta`-rings under $`B`: for a $`\delta`-ring $`D` whose structure map $`B \to D` is a
$`\delta`-map, the $`B`-algebra maps $`\operatorname{FreeDeltaAlgebra}(p, B, S) \to D` that are
$`\delta`-maps correspond to functions $`S \to D`, by restriction to the generators $`x_{s,0}`
({forward}`TauCeti.FreeDeltaAlgebra.lift`). This is the construction used to freely $`\delta`-adjoin
elements to a $`\delta`-ring (Bhatt and Scholze, _Prisms and prismatic cohomology_, Lemma 2.11 and
Remark 2.7).

As for {name}`TauCeti.FreeDeltaRing`, the free $`\delta`-algebra is a type synonym, here for
$`B \otimes_{\mathbb{Z}} \operatorname{FreeDeltaRing}(p, S)`, so that its $`\delta`-structure is an
instance only on the synonym.

## Main definitions

* {forward}`TauCeti.FreeDeltaAlgebra` of $`p`, $`B` and $`S`: the free $`\delta`-$`B`-algebra on
  $`S`, with generators {forward}`TauCeti.FreeDeltaAlgebra.X` applied to $`s` and $`n` standing for
  $`x_{s,n}`.
* {forward}`TauCeti.FreeDeltaAlgebra.ofFreeDeltaRing`: the inclusion of the free $`\delta`-ring, a
  $`\delta`-map ({forward}`TauCeti.FreeDeltaAlgebra.isDeltaMap_ofFreeDeltaRing`).
* {forward}`TauCeti.FreeDeltaAlgebra.lift`: the universal property, $`(S \to D) \simeq` the
  $`B`-algebra maps from {forward_lean (ns := TauCeti)}`FreeDeltaAlgebra p B S` to $`D` that are
  $`\delta`-maps.

## Main results

* {forward}`TauCeti.FreeDeltaAlgebra.isDeltaMap_algebraMap`: the structure map
  $`B \to \operatorname{FreeDeltaAlgebra}(p, B, S)` is a $`\delta`-map.
* {forward}`TauCeti.FreeDeltaAlgebra.delta_X`: $`\delta x_{s,n} = x_{s,n+1}`.
* {forward}`TauCeti.FreeDeltaAlgebra.frobenius_X`:
  $`\varphi(x_{s,n}) = x_{s,n}^p + p \cdot x_{s,n+1}`.
* {forward}`TauCeti.FreeDeltaAlgebra.lift_apply_X`: the $`\delta`-map attached to $`f` sends
  $`x_{s,n}` to $`\delta^n (f s)`.
* {forward}`TauCeti.FreeDeltaAlgebra.algHom_ext`: $`B`-algebra maps out of the free
  $`\delta`-algebra agreeing on every $`x_{s,n}` are equal.
* {forward}`TauCeti.FreeDeltaAlgebra.isDeltaMap_ext`: $`B`-algebra $`\delta`-maps out of the free
  $`\delta`-algebra agreeing on every $`x_{s,0}` are equal.

## References

* B. Bhatt and P. Scholze, _Prisms and prismatic cohomology_, Ann. of Math. 196 (2022),
  Remark 2.7 and Lemma 2.11.
-/

public section

noncomputable section

open scoped TensorProduct

namespace TauCeti

open DeltaRing

/-- The free $`\delta`-algebra on a type {lean}`S` over a ring {lean}`B`, for the prime {lean}`p`:
the polynomial ring
$`B \otimes_{\mathbb{Z}} \operatorname{FreeDeltaRing}(p, S) = B[x_{s,n} \mid s \in S, n \in \mathbb{N}]`.
When {lean}`B` is a $`\delta`-ring it carries the tensor product $`\delta`-structure, with
$`\delta x_{s,n} = x_{s,n+1}` ({forward}`TauCeti.FreeDeltaAlgebra.delta_X`), and is free on
{lean}`S` among $`\delta`-rings under {lean}`B` ({forward}`TauCeti.FreeDeltaAlgebra.lift`). -/
def FreeDeltaAlgebra (p : ℕ) (B : Type*) [CommRing B] (S : Type*) : Type _ :=
  B ⊗[ℤ] FreeDeltaRing p S

namespace FreeDeltaAlgebra

variable (p : ℕ) (B : Type*) [CommRing B] (S : Type*)

instance instCommRing : CommRing (FreeDeltaAlgebra p B S) :=
  inferInstanceAs (CommRing (B ⊗[ℤ] FreeDeltaRing p S))

instance instAlgebra : Algebra B (FreeDeltaAlgebra p B S) :=
  inferInstanceAs (Algebra B (B ⊗[ℤ] FreeDeltaRing p S))

/-- The free $`\delta`-algebra on {lean}`S` over {lean}`B` is the tensor product
{lean}`B ⊗[ℤ] FreeDeltaRing p S`. -/
def equivTensorProduct : FreeDeltaAlgebra p B S ≃ₐ[B] B ⊗[ℤ] FreeDeltaRing p S :=
  AlgEquiv.refl

variable {p B S}

/-- The generator $`x_{s,n}` of the free $`\delta`-algebra, the image of the generator of the free
$`\delta`-ring. -/
def X (s : S) (n : ℕ) : FreeDeltaAlgebra p B S :=
  (equivTensorProduct p B S).symm ((1 : B) ⊗ₜ FreeDeltaRing.X s n)

/-- The identification with the tensor product sends $`x_{s,n}` to $`1 \otimes x_{s,n}`. -/
@[simp]
theorem equivTensorProduct_X (s : S) (n : ℕ) :
    equivTensorProduct p B S (X s n) = (1 : B) ⊗ₜ FreeDeltaRing.X s n :=
  (equivTensorProduct p B S).apply_symm_apply _

variable (B) in
/-- The inclusion of the free $`\delta`-ring, $`x_{s,n} \mapsto x_{s,n}`, as the ring homomorphism
$`y \mapsto 1 \otimes y`. -/
def ofFreeDeltaRing : FreeDeltaRing p S →+* FreeDeltaAlgebra p B S :=
  (equivTensorProduct p B S).symm.toRingHom.comp
    (Algebra.TensorProduct.includeRight (R := ℤ) (A := B) (B := FreeDeltaRing p S) :
      FreeDeltaRing p S →+* B ⊗[ℤ] FreeDeltaRing p S)

/-- The inclusion of the free $`\delta`-ring sends $`x_{s,n}` to $`x_{s,n}`. -/
@[simp]
theorem ofFreeDeltaRing_X (s : S) (n : ℕ) :
    ofFreeDeltaRing B (FreeDeltaRing.X (p := p) s n) = X s n := by
  simp [ofFreeDeltaRing, X]

/-- Two {lean}`B`-algebra maps out of the free $`\delta`-algebra agreeing on every generator
$`x_{s,n}` are equal. -/
@[ext]
theorem algHom_ext {D : Type*} [Semiring D] [Algebra B D] {f g : FreeDeltaAlgebra p B S →ₐ[B] D}
    (h : ∀ s n, f (X s n) = g (X s n)) : f = g := by
  have hr := FreeDeltaRing.ringHom_ext
    (f := (f : FreeDeltaAlgebra p B S →+* D).comp (ofFreeDeltaRing B))
    (g := (g : FreeDeltaAlgebra p B S →+* D).comp (ofFreeDeltaRing B))
    fun s n => by simpa using h s n
  -- On `B ⊗ 1` both maps are the structure map `B → D`, and on `1 ⊗ FreeDeltaRing p S` they
  -- agree by `hr`. (`Algebra.TensorProduct.ext` would need `Algebra ℤ D`, which a semiring `D`
  -- does not carry.)
  have := Algebra.TensorProduct.ringHom_ext
    (f := (f : FreeDeltaAlgebra p B S →+* D).comp (equivTensorProduct p B S).symm.toRingHom)
    (g := (g : FreeDeltaAlgebra p B S →+* D).comp (equivTensorProduct p B S).symm.toRingHom)
    (RingHom.ext fun b => by
      have hb : algebraMap B (B ⊗[ℤ] FreeDeltaRing p S) b = b ⊗ₜ 1 := by
        rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self_apply]
      simp only [RingHom.comp_apply, Algebra.TensorProduct.includeLeftRingHom_apply, ← hb]
      simp only [RingEquiv.toRingHom_eq_coe, AlgEquiv.coe_toRingEquiv,
        AlgEquiv.commutes, RingHom.coe_coe, AlgHom.commutes])
    hr
  exact AlgHom.ext fun x => by simpa using RingHom.congr_fun this (equivTensorProduct p B S x)

variable [Fact p.Prime] [DeltaRing p B]

variable (p B S) in
/-- The tensor product $`\delta`-structure on {lean}`B ⊗[ℤ] FreeDeltaRing p S`, a local instance in
this file. -/
@[instance_reducible]
private def tensorDeltaRing : DeltaRing p (B ⊗[ℤ] FreeDeltaRing p S) :=
  DeltaRing.tensorProduct p isDeltaMap_algebraMap_int isDeltaMap_algebraMap_int

attribute [local instance] tensorDeltaRing

variable (p B S) in
/-- The $`\delta`-structure of the free $`\delta`-algebra: the tensor product $`\delta`-structure on
{lean}`B ⊗[ℤ] FreeDeltaRing p S`. -/
@[instance_reducible]
def instDeltaRing : DeltaRing p (FreeDeltaAlgebra p B S) :=
  tensorDeltaRing p B S

attribute [instance] instDeltaRing

/-- The identification with the tensor product is a $`\delta`-map in both directions, since the
$`\delta`-structure of the free $`\delta`-algebra is by definition the tensor product
$`\delta`-structure. -/
private theorem isDeltaMap_equivTensorProduct :
    IsDeltaMap p (equivTensorProduct p B S).toRingHom ∧
      IsDeltaMap p (equivTensorProduct p B S).symm.toRingHom :=
  ⟨⟨fun _ => rfl⟩, ⟨fun _ => rfl⟩⟩

/-- The structure map {lean}`B → FreeDeltaAlgebra p B S` is a $`\delta`-map. -/
theorem isDeltaMap_algebraMap : IsDeltaMap p (algebraMap B (FreeDeltaAlgebra p B S)) := by
  have h : algebraMap B (FreeDeltaAlgebra p B S) =
      (equivTensorProduct p B S).symm.toRingHom.comp
        Algebra.TensorProduct.includeLeftRingHom := by
    ext b
    simp
  rw [h]
  exact isDeltaMap_equivTensorProduct.2.comp
    (isDeltaMap_includeLeft_tensorProduct isDeltaMap_algebraMap_int isDeltaMap_algebraMap_int)

/-- $`\delta` of a scalar {lean}`b` in the free $`\delta`-algebra is the scalar $`\delta b`. -/
@[simp]
theorem delta_algebraMap (b : B) :
    delta p (algebraMap B (FreeDeltaAlgebra p B S) b) = algebraMap B _ (delta p b) :=
  (isDeltaMap_algebraMap.map_delta b).symm

/-- The inclusion of the free $`\delta`-ring, $`x_{s,n} \mapsto x_{s,n}`, is a $`\delta`-map. -/
theorem isDeltaMap_ofFreeDeltaRing : IsDeltaMap p (ofFreeDeltaRing (p := p) B (S := S)) := by
  rw [ofFreeDeltaRing]
  exact isDeltaMap_equivTensorProduct.2.comp
    (isDeltaMap_includeRight_tensorProduct isDeltaMap_algebraMap_int isDeltaMap_algebraMap_int)

/-- $`\delta x_{s,n} = x_{s,n+1}` in the free $`\delta`-algebra. -/
@[simp]
theorem delta_X (s : S) (n : ℕ) :
    delta p (X s n : FreeDeltaAlgebra p B S) = X s (n + 1) := by
  simpa using ((isDeltaMap_ofFreeDeltaRing (p := p) (B := B)).map_delta (FreeDeltaRing.X s n)).symm

/-- $`\delta^k x_{s,n} = x_{s,n+k}` in the free $`\delta`-algebra. -/
@[simp]
theorem delta_iterate_X (s : S) (n k : ℕ) :
    (delta p)^[k] (X s n : FreeDeltaAlgebra p B S) = X s (n + k) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, delta_X, add_assoc]

/-- The Frobenius of the free $`\delta`-algebra:
$`\varphi(x_{s,n}) = x_{s,n}^p + p \cdot x_{s,n+1}`. -/
@[simp]
theorem frobenius_X (s : S) (n : ℕ) :
    frobenius p (FreeDeltaAlgebra p B S) (X s n) =
      X s n ^ p + (p : FreeDeltaAlgebra p B S) * X s (n + 1) := by
  rw [frobenius_apply, delta_X]

section Lift

variable {D : Type*} [CommRing D] [DeltaRing p D] [Algebra B D]

/-- Two {lean}`B`-algebra maps out of the free $`\delta`-algebra that are $`\delta`-maps and agree
on every generator $`x_{s,0}` are equal. -/
theorem isDeltaMap_ext {f g : FreeDeltaAlgebra p B S →ₐ[B] D}
    (hf : IsDeltaMap p (f : FreeDeltaAlgebra p B S →+* D))
    (hg : IsDeltaMap p (g : FreeDeltaAlgebra p B S →+* D))
    (h : ∀ s, f (X s 0) = g (X s 0)) : f = g := by
  have hr := FreeDeltaRing.isDeltaMap_ext (hf.comp isDeltaMap_ofFreeDeltaRing)
    (hg.comp isDeltaMap_ofFreeDeltaRing) fun s => by simpa using h s
  exact algHom_ext fun s n => by simpa using RingHom.congr_fun hr (FreeDeltaRing.X s n)

variable (p B) in
/-- The {lean}`B`-algebra map out of the free $`\delta`-algebra attached to $`f : S \to D`, sending
$`x_{s,n}` to $`\delta^n (f s)`. -/
private def liftAlgHom (f : S → D) : FreeDeltaAlgebra p B S →ₐ[B] D :=
  (Algebra.TensorProduct.lift (Algebra.ofId B D)
    (FreeDeltaRing.lift p S D f).val.toIntAlgHom fun _ _ => Commute.all _ _).comp
    (equivTensorProduct p B S).toAlgHom

variable (hD : IsDeltaMap p (algebraMap B D))
include hD

private theorem isDeltaMap_liftAlgHom (f : S → D) :
    IsDeltaMap p (liftAlgHom p B f : FreeDeltaAlgebra p B S →+* D) := by
  -- On the tensor product, `liftAlgHom` is the product map of `B → D` and the lift of `f`.
  have h : (liftAlgHom p B f : FreeDeltaAlgebra p B S →+* D) =
      (Algebra.TensorProduct.productMap ((Algebra.ofId B D).restrictScalars ℤ)
        (FreeDeltaRing.lift p S D f).val.toIntAlgHom : B ⊗[ℤ] FreeDeltaRing p S →+* D).comp
        (equivTensorProduct p B S).toRingHom := by
    ext x
    simp only [liftAlgHom, RingHom.coe_comp, Function.comp_apply, AlgHom.comp_apply,
      AlgEquiv.coe_toAlgHom, RingEquiv.toRingHom_eq_coe, AlgEquiv.coe_toRingEquiv,
      RingHom.coe_coe]
    induction equivTensorProduct p B S x using TensorProduct.inductionOn with
    | tmul b y => simp
    | add y z hy hz => rw [map_add, map_add, hy, hz]
  rw [h]
  exact (isDeltaMap_productMap isDeltaMap_algebraMap_int isDeltaMap_algebraMap_int hD
    (FreeDeltaRing.lift p S D f).property).comp isDeltaMap_equivTensorProduct.1

omit hD [DeltaRing p B] in
private theorem liftAlgHom_X (f : S → D) (s : S) (n : ℕ) :
    liftAlgHom p B f (X s n) = (delta p)^[n] (f s) := by
  simp [liftAlgHom, FreeDeltaRing.lift_apply_X]

variable (p B S) in
/-- *The universal property of the free $`\delta`-algebra.* For a $`\delta`-ring {lean}`D` whose
structure map $`B \to D` is a $`\delta`-map, the {lean}`B`-algebra maps
{lean}`FreeDeltaAlgebra p B S →ₐ[B] D` that are $`\delta`-maps correspond to functions $`S \to D`.
The map attached to $`f` sends $`x_{s,n}` to $`\delta^n (f s)` ({forward}`lift_apply_X`), and a map
corresponds to its values on the generators $`x_{s,0}` ({forward}`lift_symm_apply`). -/
def lift : (S → D) ≃
    {f : FreeDeltaAlgebra p B S →ₐ[B] D // IsDeltaMap p (f : FreeDeltaAlgebra p B S →+* D)} where
  toFun f := ⟨liftAlgHom p B f, isDeltaMap_liftAlgHom hD f⟩
  invFun f s := f.val (X s 0)
  left_inv f := funext fun s => by
    simp only [liftAlgHom_X, Function.iterate_zero_apply]
  right_inv f := Subtype.ext <| isDeltaMap_ext (isDeltaMap_liftAlgHom hD _) f.property fun s => by
    simp only [liftAlgHom_X, Function.iterate_zero_apply]

/-- The $`\delta`-map attached to $`f : S \to D` sends $`x_{s,n}` to $`\delta^n (f s)`. -/
@[simp]
theorem lift_apply_X (f : S → D) (s : S) (n : ℕ) :
    (lift p B S hD f).val (X s n) = (delta p)^[n] (f s) :=
  liftAlgHom_X f s n

/-- The function attached to a $`\delta`-map out of the free $`\delta`-algebra is its restriction to
the generators $`x_{s,0}`. -/
@[simp]
theorem lift_symm_apply
    (f : {f : FreeDeltaAlgebra p B S →ₐ[B] D // IsDeltaMap p (f : FreeDeltaAlgebra p B S →+* D)})
    (s : S) :
    (lift p B S hD).symm f s = f.val (X s 0) :=
  (rfl)

end Lift

end FreeDeltaAlgebra

end TauCeti
