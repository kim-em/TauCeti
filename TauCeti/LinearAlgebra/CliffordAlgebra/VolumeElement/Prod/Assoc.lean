/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.CliffordAlgebra.VolumeElement.Prod.Orientation
public import TauCeti.LinearAlgebra.Orientation.WithLp
public import TauCeti.LinearAlgebra.QuadraticForm.WithLp.L2
import TauCeti.LinearAlgebra.CliffordAlgebra.Prod.Assoc
import TauCeti.LinearAlgebra.CliffordAlgebra.Prod.Map
import TauCeti.LinearAlgebra.LinearEquiv.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Associativity of graded tensor products of complex Clifford modules

For even-dimensional oriented real inner product spaces $`(U, o_1)` and $`(V, o_2)` with
$`Q_1(u) = -\|u\|^2`, $`Q_2(v) = -\|v\|^2`, $`o_{12}` equal to $`o_1 \times o_2` transported along
the inverse of {name}`WithLp.linearEquiv` for $`p = 2` on $`U \times V`, and arbitrary $`(W, Q_3)`,
the associator {name}`TensorProduct.assoc` over $`\mathbb{C}` from $`(E \otimes F) \otimes G` to
$`E \otimes (F \otimes G)` intertwines the two iterated {name}`CliffordAlgebra.complexProdTensor`
actions along {name}`QuadraticMap.IsometryEquiv.withLpProdAssoc`. When $`(W, o_3)` is also
even-dimensional, it carries the left-associated product volume element to the right-associated one.

## Main results

* {forward}`CliffordAlgebra.conjAlgEquiv_assoc_complexProdTensor` and
  {forward}`CliffordAlgebra.assoc_complexProdTensor`: the associator {name}`TensorProduct.assoc`
  over $`\mathbb{C}` on $`(E \otimes F) \otimes G` intertwines the two iterated
  {name (full := CliffordAlgebra.complexProdTensor)}`complexProdTensor` actions along
  {name}`QuadraticMap.IsometryEquiv.withLpProdAssoc` when $`o_{12}` is $`o_1 \times o_2` transported
  along the inverse of {name}`WithLp.linearEquiv` for $`p = 2` on $`U \times V`.
* {forward}`CliffordAlgebra.assoc_complexProdTensor_complexVolume`: for even-dimensional $`(W, o_3)`
  and any quadratic form $`Q_3`, the associator {name}`TensorProduct.assoc` over $`\mathbb{C}` on
  $`(E \otimes F) \otimes G` carries the left-associated volume action to the right-associated one
  when $`o_R` is transported from $`o_L` along {name}`LinearEquiv.withLpProdAssoc`.

## References

* H. B. Lawson and M.-L. Michelsohn, _Spin Geometry_ (1989), Chapter I, §5.
* L. Nicolaescu, _Lectures on the Geometry of Manifolds_, Chapter 2, §2.2.
-/

public section

noncomputable section

open Module
open scoped TensorProduct

namespace CliffordAlgebra

variable {U V W : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  {Q₁ : QuadraticForm ℝ U} {Q₂ : QuadraticForm ℝ V} {Q₃ : QuadraticForm ℝ W}
  {Q₁₂ : QuadraticForm ℝ (WithLp 2 (U × V))} {Q₂₃ : QuadraticForm ℝ (WithLp 2 (V × W))}
  {Q_L : QuadraticForm ℝ (WithLp 2 (WithLp 2 (U × V) × W))}
  {Q_R : QuadraticForm ℝ (WithLp 2 (U × WithLp 2 (V × W)))}
  (hQ₁₂ : ∀ x, Q₁₂ x = Q₁ (WithLp.ofLp x).1 + Q₂ (WithLp.ofLp x).2)
  (hQ₂₃ : ∀ x, Q₂₃ x = Q₂ (WithLp.ofLp x).1 + Q₃ (WithLp.ofLp x).2)
  (hQ_L : ∀ x, Q_L x = Q₁₂ (WithLp.ofLp x).1 + Q₃ (WithLp.ofLp x).2)
  (hQ_R : ∀ x, Q_R x = Q₁ (WithLp.ofLp x).1 + Q₂₃ (WithLp.ofLp x).2)
  [FiniteDimensional ℝ U] {k : ℕ} [Fact (finrank ℝ U = k)] (o₁ : Orientation ℝ U (Fin k))
  [FiniteDimensional ℝ V] {n : ℕ} [Fact (finrank ℝ V = n)] (o₂ : Orientation ℝ V (Fin n))
  [Fact (finrank ℝ (WithLp 2 (U × V)) = k + n)]
  (o₁₂ : Orientation ℝ (WithLp 2 (U × V)) (Fin (k + n)))
  (hQ₁ : ∀ u, Q₁ u = -‖u‖ ^ 2) (hk : Even k)
  (hQ₂ : ∀ v, Q₂ v = -‖v‖ ^ 2) (hn : Even n)
  {E F G : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
  [AddCommGroup G] [Module ℂ G]
  (ρ₁ : CliffordAlgebra (Q₁.baseChange ℂ) →ₐ[ℂ] Module.End ℂ E)
  (ρ₂ : CliffordAlgebra (Q₂.baseChange ℂ) →ₐ[ℂ] Module.End ℂ F)
  (ρ₃ : CliffordAlgebra (Q₃.baseChange ℂ) →ₐ[ℂ] Module.End ℂ G)

include hQ₁ hQ₂ in
omit [Fact (finrank ℝ (WithLp 2 (U × V)) = k + n)] in
private theorem tensorProduct_map_complexVolume_mul_self :
    TensorProduct.map (ρ₁ (complexVolume Q₁ o₁)) (ρ₂ (complexVolume Q₂ o₂)) *
        TensorProduct.map (ρ₁ (complexVolume Q₁ o₁)) (ρ₂ (complexVolume Q₂ o₂)) = 1 := by
  rw [← TensorProduct.map_mul, map_complexVolume_mul_self o₁ hQ₁ ρ₁,
    map_complexVolume_mul_self o₂ hQ₂ ρ₂, TensorProduct.map_one]

private theorem complexProdTensor_assoc_left
    (ho₁₂ : (o₁.prod o₂ Fact.out Fact.out).map (Fin (k + n))
      (WithLp.linearEquiv 2 ℝ (U × V)).symm = o₁₂) :
    complexProdTensor hQ_L o₁₂ (QuadraticForm.withLpProd_eq_neg_norm_sq hQ₁₂ hQ₁ hQ₂)
        (hk.add hn) (complexProdTensor hQ₁₂ o₁ hQ₁ hk ρ₁ ρ₂) ρ₃ =
      (AlgHom.cliffordProdTensor
        (AlgHom.cliffordProdTensor ρ₁ (ρ₁ (complexVolume Q₁ o₁))
          (map_complexVolume_mul_self o₁ hQ₁ ρ₁) (map_complexVolume_mul_map_ι o₁ hk ρ₁) ρ₂)
        (TensorProduct.map (ρ₁ (complexVolume Q₁ o₁)) (ρ₂ (complexVolume Q₂ o₂)))
        (tensorProduct_map_complexVolume_mul_self o₁ o₂ hQ₁ hQ₂ ρ₁ ρ₂)
        (AlgHom.map_mul_cliffordProdTensor_ι ρ₁ (ρ₁ (complexVolume Q₁ o₁))
          (map_complexVolume_mul_self o₁ hQ₁ ρ₁) (map_complexVolume_mul_map_ι o₁ hk ρ₁)
          ρ₂ (ρ₂ (complexVolume Q₂ o₂)) (map_complexVolume_mul_map_ι o₂ hn ρ₂))
        ρ₃).comp
        (map ((((QuadraticMap.IsometryEquiv.withLpProd hQ₁₂).baseChangeProd ℂ).toIsometry.prodMap
            (QuadraticMap.Isometry.id (Q₃.baseChange ℂ))).comp
          ((QuadraticMap.IsometryEquiv.withLpProd hQ_L).baseChangeProd ℂ).toIsometry)) := by
  set γ₁ := ρ₁ (complexVolume Q₁ o₁)
  set γ₂ := ρ₂ (complexVolume Q₂ o₂)
  set ρ₁₂_std := AlgHom.cliffordProdTensor ρ₁ γ₁
    (map_complexVolume_mul_self o₁ hQ₁ ρ₁) (map_complexVolume_mul_map_ι o₁ hk ρ₁) ρ₂
  set e₁₂ := ((QuadraticMap.IsometryEquiv.withLpProd hQ₁₂).baseChangeProd ℂ).toIsometry
  have hγ₁₂_sq := tensorProduct_map_complexVolume_mul_self o₁ o₂ hQ₁ hQ₂ ρ₁ ρ₂
  have hγ₁₂_anti := AlgHom.map_mul_cliffordProdTensor_ι ρ₁ γ₁
    (map_complexVolume_mul_self o₁ hQ₁ ρ₁) (map_complexVolume_mul_map_ι o₁ hk ρ₁) ρ₂ γ₂
    (map_complexVolume_mul_map_ι o₂ hn ρ₂)
  have hvol := complexProdTensor_complexVolume_of_map_prod hQ₁₂ o₁ hQ₁ hk ρ₁ ρ₂ o₂ o₁₂ hn ho₁₂
  have hcomp := AlgHom.cliffordProdTensor_comp_prodMap ρ₁₂_std (TensorProduct.map γ₁ γ₂)
    hγ₁₂_sq hγ₁₂_anti ρ₃ e₁₂ (QuadraticMap.Isometry.id (Q₃.baseChange ℂ))
  simp only [CliffordAlgebra.map_id, AlgHom.comp_id] at hcomp
  have hγ'ρ (v : ℂ ⊗[ℝ] WithLp 2 (U × V)) :
      TensorProduct.map γ₁ γ₂ * (ρ₁₂_std.comp (map e₁₂)) (ι (Q₁₂.baseChange ℂ) v) =
        -((ρ₁₂_std.comp (map e₁₂)) (ι (Q₁₂.baseChange ℂ) v) * TensorProduct.map γ₁ γ₂) := by
    rw [AlgHom.comp_apply, map_apply_ι]
    exact hγ₁₂_anti (e₁₂ v)
  have hL := complexProdTensor_eq_comp hQ₁₂ o₁ hQ₁ hk ρ₁ ρ₂
  rw [complexProdTensor_eq_comp,
    AlgHom.cliffordProdTensor_congr (hγ' := hγ₁₂_sq) (hγ'ρ := hγ'ρ) hL hvol rfl, ← hcomp]
  simp only [AlgHom.comp_assoc, map_comp_map]
  rfl

omit [Fact (finrank ℝ (WithLp 2 (U × V)) = k + n)] in
private theorem complexProdTensor_assoc_right :
    complexProdTensor hQ_R o₁ hQ₁ hk ρ₁ (complexProdTensor hQ₂₃ o₂ hQ₂ hn ρ₂ ρ₃) =
      (AlgHom.cliffordProdTensor ρ₁ (ρ₁ (complexVolume Q₁ o₁))
        (map_complexVolume_mul_self o₁ hQ₁ ρ₁) (map_complexVolume_mul_map_ι o₁ hk ρ₁)
        (AlgHom.cliffordProdTensor ρ₂ (ρ₂ (complexVolume Q₂ o₂))
          (map_complexVolume_mul_self o₂ hQ₂ ρ₂)
          (map_complexVolume_mul_map_ι o₂ hn ρ₂) ρ₃)).comp
        (map (((QuadraticMap.Isometry.id (Q₁.baseChange ℂ)).prodMap
            ((QuadraticMap.IsometryEquiv.withLpProd hQ₂₃).baseChangeProd ℂ).toIsometry).comp
          ((QuadraticMap.IsometryEquiv.withLpProd hQ_R).baseChangeProd ℂ).toIsometry)) := by
  set γ₁ := ρ₁ (complexVolume Q₁ o₁)
  set γ₂ := ρ₂ (complexVolume Q₂ o₂)
  set ρ₂₃_std := AlgHom.cliffordProdTensor ρ₂ γ₂
    (map_complexVolume_mul_self o₂ hQ₂ ρ₂) (map_complexVolume_mul_map_ι o₂ hn ρ₂) ρ₃
  set e₂₃ := ((QuadraticMap.IsometryEquiv.withLpProd hQ₂₃).baseChangeProd ℂ).toIsometry
  have hcomp := AlgHom.cliffordProdTensor_comp_prodMap ρ₁ γ₁ (map_complexVolume_mul_self o₁ hQ₁ ρ₁)
    (map_complexVolume_mul_map_ι o₁ hk ρ₁) ρ₂₃_std (QuadraticMap.Isometry.id (Q₁.baseChange ℂ)) e₂₃
  simp only [CliffordAlgebra.map_id, AlgHom.comp_id] at hcomp
  have hR := complexProdTensor_eq_comp hQ₂₃ o₂ hQ₂ hn ρ₂ ρ₃
  rw [complexProdTensor_eq_comp,
    AlgHom.cliffordProdTensor_congr (hγ' := map_complexVolume_mul_self o₁ hQ₁ ρ₁)
      (hγ'ρ := map_complexVolume_mul_map_ι o₁ hk ρ₁) rfl rfl hR, ← hcomp]
  simp only [AlgHom.comp_assoc, map_comp_map]
  rfl

/-- *Associativity of {name}`complexProdTensor` (algebra-map form).* When {lean}`o₁₂` is
{lean}`o₁.prod o₂` transported along {lean}`(WithLp.linearEquiv 2 ℝ (U × V)).symm`, conjugating the
left-associated action on $`(E \otimes F) \otimes G` by {lean}`TensorProduct.assoc ℂ E F G` gives
the right-associated action on $`E \otimes (F \otimes G)` transported along
{name}`QuadraticMap.IsometryEquiv.withLpProdAssoc`. -/
theorem conjAlgEquiv_assoc_complexProdTensor
    (ho₁₂ : (o₁.prod o₂ Fact.out Fact.out).map (Fin (k + n))
      (WithLp.linearEquiv 2 ℝ (U × V)).symm = o₁₂) :
    ((TensorProduct.assoc ℂ E F G).conjAlgEquiv ℂ).toAlgHom.comp
        (complexProdTensor hQ_L o₁₂ (QuadraticForm.withLpProd_eq_neg_norm_sq hQ₁₂ hQ₁ hQ₂)
          (hk.add hn) (complexProdTensor hQ₁₂ o₁ hQ₁ hk ρ₁ ρ₂) ρ₃) =
      (complexProdTensor hQ_R o₁ hQ₁ hk ρ₁
          (complexProdTensor hQ₂₃ o₂ hQ₂ hn ρ₂ ρ₃)).comp
        (map ((QuadraticMap.IsometryEquiv.withLpProdAssoc hQ₁₂ hQ₂₃ hQ_L
          hQ_R).toIsometry.baseChange ℂ)) := by
  rw [complexProdTensor_assoc_left hQ₁₂ hQ_L o₁ o₂ o₁₂ hQ₁ hk hQ₂ hn ρ₁ ρ₂ ρ₃ ho₁₂,
    complexProdTensor_assoc_right hQ₂₃ hQ_R o₁ o₂ hQ₁ hk hQ₂ hn ρ₁ ρ₂ ρ₃,
    ← AlgHom.comp_assoc,
    AlgHom.conjAlgEquiv_cliffordProdTensor_assoc ρ₁ (ρ₁ (complexVolume Q₁ o₁))
      (map_complexVolume_mul_self o₁ hQ₁ ρ₁) (map_complexVolume_mul_map_ι o₁ hk ρ₁) ρ₂
      (ρ₂ (complexVolume Q₂ o₂)) (map_complexVolume_mul_self o₂ hQ₂ ρ₂)
      (map_complexVolume_mul_map_ι o₂ hn ρ₂) ρ₃,
    equivOfIsometry_toAlgHom]
  simp only [AlgHom.comp_assoc, map_comp_map]
  rw [QuadraticMap.IsometryEquiv.withLpProdAssoc_toIsometry_baseChange]

/-- *Associativity of {name}`complexProdTensor` (pointwise form).* When {lean}`o₁₂` is
{lean}`o₁.prod o₂` transported along {lean}`(WithLp.linearEquiv 2 ℝ (U × V)).symm`,
{lean}`TensorProduct.assoc ℂ E F G` intertwines the two iterated {name}`complexProdTensor` actions
for every Clifford element {lean}`a` and tensor $`t : (E \otimes F) \otimes G`. -/
theorem assoc_complexProdTensor
    (ho₁₂ : (o₁.prod o₂ Fact.out Fact.out).map (Fin (k + n))
      (WithLp.linearEquiv 2 ℝ (U × V)).symm = o₁₂)
    (a : CliffordAlgebra (Q_L.baseChange ℂ)) (t : (E ⊗[ℂ] F) ⊗[ℂ] G) :
    (TensorProduct.assoc ℂ E F G)
        (complexProdTensor hQ_L o₁₂ (QuadraticForm.withLpProd_eq_neg_norm_sq hQ₁₂ hQ₁ hQ₂)
          (hk.add hn) (complexProdTensor hQ₁₂ o₁ hQ₁ hk ρ₁ ρ₂) ρ₃ a t) =
      complexProdTensor hQ_R o₁ hQ₁ hk ρ₁
        (complexProdTensor hQ₂₃ o₂ hQ₂ hn ρ₂ ρ₃)
        (map ((QuadraticMap.IsometryEquiv.withLpProdAssoc hQ₁₂ hQ₂₃ hQ_L
          hQ_R).toIsometry.baseChange ℂ) a)
        ((TensorProduct.assoc ℂ E F G) t) :=
  (LinearEquiv.conjAlgEquiv_toAlgHom_comp_eq_iff _ _ _).1
    (conjAlgEquiv_assoc_complexProdTensor hQ₁₂ hQ₂₃ hQ_L hQ_R o₁ o₂ o₁₂ hQ₁ hk hQ₂ hn
      ρ₁ ρ₂ ρ₃ ho₁₂) a t

/-- *Associativity on the product volume element.* When $`(W, o_3)` is also even-dimensional and
{lean}`o_R` is obtained from the left-associated product orientation {lean}`o_L` along
{name}`LinearEquiv.withLpProdAssoc`, {lean}`TensorProduct.assoc ℂ E F G` carries the left-associated
volume action $`(\Gamma_U \otimes \Gamma_V) \otimes \omega_W` to
$`\Gamma_U \otimes (\Gamma_V \otimes \omega_W)`. -/
theorem assoc_complexProdTensor_complexVolume
    [FiniteDimensional ℝ W] {m : ℕ} [Fact (finrank ℝ W = m)] (o₃ : Orientation ℝ W (Fin m))
    [Fact (finrank ℝ (WithLp 2 (V × W)) = n + m)]
    (o₂₃ : Orientation ℝ (WithLp 2 (V × W)) (Fin (n + m)))
    [Fact (finrank ℝ (WithLp 2 (WithLp 2 (U × V) × W)) = k + n + m)]
    (o_L : Orientation ℝ (WithLp 2 (WithLp 2 (U × V) × W)) (Fin (k + n + m)))
    [Fact (finrank ℝ (WithLp 2 (U × WithLp 2 (V × W))) = k + (n + m))]
    (o_R : Orientation ℝ (WithLp 2 (U × WithLp 2 (V × W))) (Fin (k + (n + m))))
    (hm : Even m)
    (ho₁₂ : (o₁.prod o₂ Fact.out Fact.out).map (Fin (k + n))
      (WithLp.linearEquiv 2 ℝ (U × V)).symm = o₁₂)
    (ho₂₃ : (o₂.prod o₃ Fact.out Fact.out).map (Fin (n + m))
      (WithLp.linearEquiv 2 ℝ (V × W)).symm = o₂₃)
    (ho_L : (o₁₂.prod o₃ Fact.out Fact.out).map (Fin (k + n + m))
      (WithLp.linearEquiv 2 ℝ (WithLp 2 (U × V) × W)).symm = o_L)
    (ho_R : Orientation.reindex ℝ (WithLp 2 (U × WithLp 2 (V × W))) (finCongr (add_assoc k n m))
      (o_L.map (Fin (k + n + m)) (LinearEquiv.withLpProdAssoc 2 ℝ U V W)) = o_R)
    (t : (E ⊗[ℂ] F) ⊗[ℂ] G) :
    (TensorProduct.assoc ℂ E F G)
        (complexProdTensor hQ_L o₁₂ (QuadraticForm.withLpProd_eq_neg_norm_sq hQ₁₂ hQ₁ hQ₂)
          (hk.add hn) (complexProdTensor hQ₁₂ o₁ hQ₁ hk ρ₁ ρ₂) ρ₃ (complexVolume Q_L o_L) t) =
      complexProdTensor hQ_R o₁ hQ₁ hk ρ₁
        (complexProdTensor hQ₂₃ o₂ hQ₂ hn ρ₂ ρ₃) (complexVolume Q_R o_R)
        ((TensorProduct.assoc ℂ E F G) t) := by
  have ho_R' : (o₁.prod o₂₃ Fact.out Fact.out).map (Fin (k + (n + m)))
      (WithLp.linearEquiv 2 ℝ (U × WithLp 2 (V × W))).symm = o_R := by
    have hassoc := Orientation.map_withLpProdAssoc_prod (p := 2) o₁ o₂ o₃
      (Fact.out : finrank ℝ U = k) (Fact.out : finrank ℝ V = n) (Fact.out : finrank ℝ W = m)
    simp only [ho₁₂, ho₂₃] at hassoc
    rw [← ho_R, ← ho_L, hassoc, eq_comm, Orientation.reindex_finCongr_eq_iff]
  rw [complexProdTensor_complexVolume_of_map_prod hQ_L o₁₂
      (QuadraticForm.withLpProd_eq_neg_norm_sq hQ₁₂ hQ₁ hQ₂) (hk.add hn) _ ρ₃ o₃ o_L hm ho_L,
    complexProdTensor_complexVolume_of_map_prod hQ₁₂ o₁ hQ₁ hk ρ₁ ρ₂ o₂ o₁₂ hn ho₁₂,
    complexProdTensor_complexVolume_of_map_prod hQ_R o₁ hQ₁ hk ρ₁ _ o₂₃ o_R (hn.add hm) ho_R',
    complexProdTensor_complexVolume_of_map_prod hQ₂₃ o₂ hQ₂ hn ρ₂ ρ₃ o₃ o₂₃ hm ho₂₃]
  exact (TensorProduct.map_map_assoc _ _ _ t).symm

end CliffordAlgebra
