/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Cartan.Datum.Coxeter
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.BraidOperator.Image
import scripts.DocRoles

set_option doc.verso true

/-!
# Braid relations among the braid operators: reduction to $`E` and $`F`

Let $`T(i)` be automorphisms of $`U` = {name}`TauCeti.QuantizedEnvelopingAlgebra` $`D` $`q` with the
generator values $`\operatorname{braidImage}(D, q, i)` of Lusztig's braid operators, for example
$`\operatorname{braidOperator}(hgen, i)`. The braid relations say that the two alternating words
$`T_i T_j T_i \cdots` and $`T_j T_i T_j \cdots` of length $`m_{ij}` =
{name}`TauCeti.CartanDatum.coxeterMatrix` of $`D` at $`i, j` ($`2, 3, 4, 6` for
$`a_{ij} a_{ji} = 0, 1, 2, 3`) are equal; in the form {name}`TauCeti.ArtinGroup.IsLiftable` for
{name}`TauCeti.CartanDatum.coxeterMatrix` of $`D` and $`T` they are stated for all pairs at once,
the pairs with $`a_{ij} a_{ji} \ge 4` ($`m_{ij} = 0`) and the diagonal ($`m_{ii} = 1`) being
trivial.

This file shows that the braid relations hold on the torus, and so reduces them to the generators
$`E_l` and $`F_l`: any word in the $`T(i)` sends $`K_y` to $`K_{w y}` for the corresponding word
$`w` in the simple reflections of $`Y`, and those satisfy the braid relations
({name}`TauCeti.CartanDatum.isLiftable_coreflection`). It also records that a word in operators
$`T_i` with $`a_{il} = 0` fixes $`E_l` and $`F_l`. The relations on $`E_l` and $`F_l` for the
remaining $`l` are not proved here.

## Main results

* {forward}`TauCeti.QuantizedEnvelopingAlgebra.list_prod_map_k`: a word in the $`T(i)` acts on
  $`K_y` through the same word in the simple reflections of $`Y`.
* {forward}`TauCeti.QuantizedEnvelopingAlgebra.prod_map_braidWord_eq_iff`: the braid relation for
  $`i, j` holds exactly when it holds on every $`E_l` and $`F_l`.
* {forward}`TauCeti.QuantizedEnvelopingAlgebra.isLiftable_iff`: the same for all pairs at once.
* {forward}`TauCeti.QuantizedEnvelopingAlgebra.list_prod_map_e_of_cartan_eq_zero`,
  {forward}`TauCeti.QuantizedEnvelopingAlgebra.list_prod_map_f_of_cartan_eq_zero`: a word in
  operators $`T_i` with $`a_{il} = 0` fixes $`E_l` and $`F_l`.
* {forward}`TauCeti.QuantizedEnvelopingAlgebra.prod_map_alternatingWord_of_cartan_eq_zero`: so for
  $`a_{il} = a_{jl} = 0` the braid relation for $`i, j` holds on $`E_l` and $`F_l`.

## References

* G. Lusztig, _Introduction to Quantum Groups_, Progress in Mathematics 110, Birkhäuser, 1993,
  Chapter 39.
-/

public section

open CoxeterSystem (alternatingWord braidWord)

namespace TauCeti.QuantizedEnvelopingAlgebra

variable {ι X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K] [DecidableEq ι]
  {D : CartanDatum ι X Y} {q : K} {T : ι → QuantizedEnvelopingAlgebra D q ≃ₐ[K]
    QuantizedEnvelopingAlgebra D q}
  (hT : ∀ i g, T i (generator D q g) = braidImage D q i g)

include hT

private theorem apply_k (i : ι) (y : Y) :
    T i (k D q y) = k D q (D.coreflection i y) := by
  simpa only [generator_k, braidImage_k] using hT i (.k y)

private theorem apply_e_of_cartan_eq_zero {i l : ι} (h : D.cartan i l = 0) :
    T i (e D q l) = e D q l := by
  simpa only [generator_e, braidImage_e_of_cartan_eq_zero h] using hT i (.e l)

private theorem apply_f_of_cartan_eq_zero {i l : ι} (h : D.cartan i l = 0) :
    T i (f D q l) = f D q l := by
  simpa only [generator_f, braidImage_f_of_cartan_eq_zero h] using hT i (.f l)

/-- A word in the braid operators acts on the torus through the same word in the simple
reflections of {lean}`Y`: $`(T_{w_1} \cdots T_{w_n})(K_y) = K_{s_{w_1} \cdots s_{w_n} y}`. -/
theorem list_prod_map_k (w : List ι) (y : Y) :
    (w.map T).prod (k D q y) = k D q ((w.map D.coreflection).prod y) := by
  induction w generalizing y with
  | nil => simp
  | cons i w ih => simp [AlgEquiv.mul_apply, mul_apply_eq_comp, ih, apply_k hT]

/-- A word in braid operators $`T_i` with $`a_{il} = 0` fixes $`E_l`. -/
theorem list_prod_map_e_of_cartan_eq_zero {w : List ι} {l : ι} (hw : ∀ i ∈ w, D.cartan i l = 0) :
    (w.map T).prod (e D q l) = e D q l := by
  have h := (MulAction.stabilizerSubmonoid _ (e D q l)).list_prod_mem (l := w.map T) <| by
    simpa [MulAction.mem_stabilizerSubmonoid_iff, AlgEquiv.smul_def] using
      fun i hi => apply_e_of_cartan_eq_zero hT (hw i hi)
  rwa [MulAction.mem_stabilizerSubmonoid_iff, AlgEquiv.smul_def] at h

/-- A word in braid operators $`T_i` with $`a_{il} = 0` fixes $`F_l`. -/
theorem list_prod_map_f_of_cartan_eq_zero {w : List ι} {l : ι} (hw : ∀ i ∈ w, D.cartan i l = 0) :
    (w.map T).prod (f D q l) = f D q l := by
  have h := (MulAction.stabilizerSubmonoid _ (f D q l)).list_prod_mem (l := w.map T) <| by
    simpa [MulAction.mem_stabilizerSubmonoid_iff, AlgEquiv.smul_def] using
      fun i hi => apply_f_of_cartan_eq_zero hT (hw i hi)
  rwa [MulAction.mem_stabilizerSubmonoid_iff, AlgEquiv.smul_def] at h

/-- If $`a_{il} = a_{jl} = 0`, every alternating word in $`T_i` and $`T_j` fixes $`E_l` and $`F_l`,
so the braid relation for $`i, j` holds on $`E_l` and $`F_l`. -/
theorem prod_map_alternatingWord_of_cartan_eq_zero {i j l : ι} (hi : D.cartan i l = 0)
    (hj : D.cartan j l = 0) (n : ℕ) :
    ((alternatingWord i j n).map T).prod (e D q l) = e D q l ∧
      ((alternatingWord i j n).map T).prod (f D q l) = f D q l := by
  have hw : ∀ x ∈ alternatingWord i j n, D.cartan x l = 0 := fun x hx =>
    (eq_or_eq_of_mem_alternatingWord hx).elim (· ▸ hi) (· ▸ hj)
  exact ⟨list_prod_map_e_of_cartan_eq_zero hT hw, list_prod_map_f_of_cartan_eq_zero hT hw⟩

/-- *The braid relations reduce to $`E` and $`F`.* The two alternating words of length $`m_{ij}` in
$`T_i` and $`T_j` are equal exactly when they agree on every $`E_l` and every $`F_l`: on the torus
they agree by the braid relations of the simple reflections of {lean}`Y`. -/
theorem prod_map_braidWord_eq_iff (i j : ι) :
    ((braidWord D.coxeterMatrix i j).map T).prod = ((braidWord D.coxeterMatrix j i).map T).prod ↔
      ∀ l, ((braidWord D.coxeterMatrix i j).map T).prod (e D q l) =
          ((braidWord D.coxeterMatrix j i).map T).prod (e D q l) ∧
        ((braidWord D.coxeterMatrix i j).map T).prod (f D q l) =
          ((braidWord D.coxeterMatrix j i).map T).prod (f D q l) := by
  refine ⟨fun h l => by rw [h]; exact ⟨rfl, rfl⟩, fun h => ?_⟩
  refine AlgEquiv.coe_toAlgHom_injective (hom_ext (fun l => (h l).1) (fun l => (h l).2) fun y => ?_)
  have hw := (ArtinGroup.isLiftable_iff _ _).mp D.isLiftable_coreflection i j
  exact (list_prod_map_k hT _ y).trans (by rw [hw]; exact (list_prod_map_k hT _ y).symm)

/-- *The braid relations reduce to $`E` and $`F`*, for all pairs at once: the braid operators
satisfy the braid relations of {lean}`D.coxeterMatrix` exactly when, for all $`i`, $`j` and $`l`,
the two alternating words of length $`m_{ij}` agree on $`E_l` and on $`F_l`. -/
theorem isLiftable_iff :
    ArtinGroup.IsLiftable D.coxeterMatrix T ↔
      ∀ i j l, ((braidWord D.coxeterMatrix i j).map T).prod (e D q l) =
          ((braidWord D.coxeterMatrix j i).map T).prod (e D q l) ∧
        ((braidWord D.coxeterMatrix i j).map T).prod (f D q l) =
          ((braidWord D.coxeterMatrix j i).map T).prod (f D q l) :=
  (ArtinGroup.isLiftable_iff _ _).trans (forall₂_congr fun i j => prod_map_braidWord_eq_iff hT i j)

end TauCeti.QuantizedEnvelopingAlgebra
