/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Projective
public import TauCeti.LinearAlgebra.ExteriorPower.Prod.Basic
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import TauCeti.LinearAlgebra.Alternating.Conormal.Basic
import TauCeti.LinearAlgebra.ExteriorPower.WedgePairing
import scripts.DocRoles

set_option doc.verso true

/-!
# The exterior-power extension filtration

For a submodule $`N` of a module $`M` over a commutative ring, the $`n`th exterior power of $`M`
carries a decreasing filtration $`F^i \bigwedge^n M`, $`i = 0, \ldots, n + 1`: the submodule spanned
by the wedges $`v_1 \land \cdots \land v_n` with at least $`i` factors in $`N`. For a short exact
sequence $`0 \to P' \to P \to P'' \to 0` with $`N` the image of $`P'`, this is the exterior-power
extension filtration of Serre. When $`P''` is projective its graded pieces are
$`\bigwedge^i P' \otimes \bigwedge^{n-i} P''`, which is the module-level form of the sum formula
$`\lambda^n[P] = \sum_i \lambda^i[P'] \lambda^{n-i}[P'']`.

The filtration is the image of the wedge product: for every linear map $`f : M' \to M`,
$`F^i \bigwedge^{i+j} M` for $`N = \operatorname{range} f` is the image of
$`\bigwedge^i M' \otimes \bigwedge^j M \to \bigwedge^{i+j} M`, $`a \otimes b \mapsto f a \land b`.
It starts at $`F^0 = \bigwedge^n M`, ends at $`F^{n+1} = 0`, is natural in $`(M, N)`, and is
multiplicative: $`F^k \land F^l \subseteq F^{k+l}`.

For the split sequence $`0 \to M \to M \times N \to N \to 0`, the filtration defined by the first
factor corresponds, under the exterior sum comparison
$`\bigwedge^n (M \times N) \simeq \bigoplus_i \bigwedge^i M \otimes \bigwedge^{n-i} N`, to the
summands of index at least $`i`. Consequently the $`i`th component of this comparison maps $`F^i`
onto $`\bigwedge^i M \otimes \bigwedge^{n-i} N` with kernel $`F^{i+1}`.

For a surjection $`g : M \to M''`, the kernel of $`\bigwedge^n g` is $`F^1 \bigwedge^n M` for
$`N = \ker g`. Hence an exact sequence $`M' \to M \to M'' \to 0` has a canonical map
$`\bigwedge^i M' \otimes \bigwedge^j M'' \to \bigwedge^{i+j} M / F^{i+1}`,
$`a \otimes g b \mapsto f a \land b`, onto the image of $`F^i`. It is defined without a splitting
and is natural in morphisms of exact sequences, so it commutes with every automorphism of the
sequence, for instance with a group action that has no equivariant splitting. When $`M' \to M` is
injective and $`M''` is projective the sequence splits, and the ordered split comparison shows that
the canonical map is injective: it identifies $`\bigwedge^i M' \otimes \bigwedge^j M''` with the
graded piece $`F^i / F^{i+1}`.

## Main declarations

* {forward}`Submodule.exteriorPowerFiltration` applied to $`N`, $`n` and $`i`: the submodule
  $`F^i \bigwedge^n M` spanned by the wedges with at least $`i` factors in $`N`.
* {forward}`Submodule.exteriorPowerFiltration_zero`,
  {forward}`Submodule.exteriorPowerFiltration_antitone` and
  {forward}`Submodule.exteriorPowerFiltration_eq_bot_of_lt`: $`F^0 = \bigwedge^n M`, the filtration
  decreases, and $`F^i = 0` for $`i > n`.
* {forward}`LinearMap.exteriorPowerWedge` applied to $`f`, $`i` and $`j`: the wedge product
  $`\bigwedge^i M' \otimes \bigwedge^j M \to \bigwedge^{i+j} M`, $`a \otimes b \mapsto f a \land b`,
  along a linear map $`f : M' \to M`.
* {forward}`Submodule.exteriorPowerFiltration_range_eq_range`: $`F^i \bigwedge^{i+j} M` for
  $`N = \operatorname{range} f` is the range of {forward}`LinearMap.exteriorPowerWedge` applied to
  $`f`, $`i` and $`j`.
* {forward}`Submodule.map_exteriorPowerFiltration_le`: naturality in $`(M, N)`.
* {forward}`Submodule.wedge_mem_exteriorPowerFiltration`: multiplicativity,
  $`F^k \land F^l \subseteq F^{k+l}`.
* {forward}`TauCeti.exteriorPower.mem_exteriorPowerFiltration_range_inl_iff`: the ordered split
  comparison: for the first factor of $`M \times N`, $`x \in F^i` exactly when the components of
  {forward_lean (ns := TauCeti.exteriorPower)}`prodEquivTensor x` of index below $`i` vanish.
* {forward}`TauCeti.exteriorPower.prodFiltrationComponent`, with
  {forward (full := TauCeti.exteriorPower.prodFiltrationComponent_surjective)}`prodFiltrationComponent_surjective`
  and
  {forward (full := TauCeti.exteriorPower.ker_prodFiltrationComponent)}`ker_prodFiltrationComponent`:
  the $`i`th component of the exterior sum comparison maps $`F^i` onto
  $`\bigwedge^i M \otimes \bigwedge^{n-i} N` with kernel $`F^{i+1}`.
* {forward}`TauCeti.exteriorPower.ker_map_of_surjective`: for surjective $`g`, the kernel of
  $`\bigwedge^n g` is $`F^1` for $`N = \ker g`.
* {forward}`Function.Exact.exteriorPowerGradedMap`, with
  {forward (full := Function.Exact.range_exteriorPowerGradedMap)}`range_exteriorPowerGradedMap` and
  {forward (full := Function.Exact.mapQ_comp_exteriorPowerGradedMap)}`mapQ_comp_exteriorPowerGradedMap`:
  the canonical map $`\bigwedge^i M' \otimes \bigwedge^j M'' \to \bigwedge^{i+j} M / F^{i+1}` of an
  exact sequence $`M' \to M \to M'' \to 0`, its range $`F^i / F^{i+1}` and its naturality.
* {forward}`Function.Exact.exteriorPowerGradedEquiv` and
  {forward}`Function.Exact.exteriorPowerGradedComponent`: for a short exact sequence with $`M''`
  projective, the canonical isomorphism of $`\bigwedge^i M' \otimes \bigwedge^j M''` with
  $`F^i / F^{i+1}`, and the surjection $`F^i \to \bigwedge^i M' \otimes \bigwedge^j M''` with kernel
  $`F^{i+1}`.

## References

* J.-P. Serre, _Groupes de Grothendieck des schémas en groupes réductifs déployés_,
  Publ. Math. IHÉS 34 (1968), §3.7.
* C. A. Weibel, _The K-book: an introduction to algebraic K-theory_, Graduate Studies in
  Mathematics 145, American Mathematical Society, 2013, Chapter II, Example 4.1.2.
-/

public section

noncomputable section

open scoped TensorProduct DirectSum

namespace LinearMap

variable {R M M' : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup M']
  [Module R M']

/-- The wedge product $`\bigwedge^i M' \otimes \bigwedge^j M \to \bigwedge^{i+j} M`,
$`a \otimes b \mapsto f a \land b`, along a linear map $`f : M' \to M`. Its range is the {lean}`i`th
step of the extension filtration of {lean}`range f`
({forward}`Submodule.exteriorPowerFiltration_range_eq_range`). -/
def exteriorPowerWedge (f : M' →ₗ[R] M) (i j : ℕ) :
    ⋀[R]^i M' ⊗[R] ⋀[R]^j M →ₗ[R] ⋀[R]^(i + j) M :=
  TensorProduct.lift ((exteriorPower.wedge R M i j).compl₁₂ (exteriorPower.map i f) LinearMap.id)

/-- {lean}`f.exteriorPowerWedge i j` sends $`a \otimes b` to the product of $`f(a)` and {lean}`b` in
$`\bigwedge M`. -/
@[simp]
theorem coe_exteriorPowerWedge_tmul (f : M' →ₗ[R] M) (i j : ℕ) (a : ⋀[R]^i M') (b : ⋀[R]^j M) :
    (f.exteriorPowerWedge i j (a ⊗ₜ b) : ExteriorAlgebra R M) = ExteriorAlgebra.map f a * b := by
  simp [exteriorPowerWedge]

/-- Naturality of the wedge product: for a commuting square $`\beta \circ f_1 = f_2 \circ \alpha`,
the exterior power of {lean}`β` intertwines {lean}`f₁.exteriorPowerWedge i j` and
{lean}`f₂.exteriorPowerWedge i j`. -/
theorem map_comp_exteriorPowerWedge {M₂ M₂' : Type*} [AddCommGroup M₂] [Module R M₂]
    [AddCommGroup M₂'] [Module R M₂'] {f₁ : M' →ₗ[R] M} {f₂ : M₂' →ₗ[R] M₂} {α : M' →ₗ[R] M₂'}
    {β : M →ₗ[R] M₂} (h : β ∘ₗ f₁ = f₂ ∘ₗ α) (i j : ℕ) :
    exteriorPower.map (i + j) β ∘ₗ f₁.exteriorPowerWedge i j =
      f₂.exteriorPowerWedge i j ∘ₗ
        TensorProduct.map (exteriorPower.map i α) (exteriorPower.map j β) := by
  refine TensorProduct.ext' fun a b ↦ ?_
  simp only [exteriorPowerWedge, LinearMap.comp_apply, TensorProduct.map_tmul,
    TensorProduct.lift.tmul, LinearMap.compl₁₂_apply, LinearMap.id_apply,
    ← exteriorPower.wedge_map_apply, ← LinearMap.comp_apply (exteriorPower.map i _),
    ← exteriorPower.map_comp, h]

end LinearMap

namespace Submodule

variable {R M M' : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup M']
  [Module R M']

variable (N : Submodule R M)

/-- The exterior-power extension filtration $`F^i \bigwedge^n M` of a submodule {lean}`N`: the
submodule of $`\bigwedge^n M` spanned by the wedges $`v_1 \land \cdots \land v_n` with at least
{lean}`i` factors in {lean}`N`. It is decreasing in {lean}`i`
({forward}`exteriorPowerFiltration_antitone`), starts at $`F^0 = \bigwedge^n M` and vanishes for
$`i > n`. For $`N = \operatorname{range} f`, $`F^i \bigwedge^{i+j} M` is the image of the wedge
product $`\bigwedge^i M' \otimes \bigwedge^j M \to \bigwedge^{i+j} M`
({forward}`exteriorPowerFiltration_range_eq_range`). -/
def exteriorPowerFiltration (n i : ℕ) : Submodule R (⋀[R]^n M) :=
  span R (exteriorPower.ιMulti R n '' {v | ∃ s : Finset (Fin n), i ≤ s.card ∧ ∀ k ∈ s, v k ∈ N})

variable {N}

/-- A wedge of {lean}`n` vectors at least {lean}`i` of which lie in {lean}`N` belongs to
$`F^i \bigwedge^n M`.
-/
theorem ιMulti_mem_exteriorPowerFiltration {n i : ℕ} {v : Fin n → M} {s : Finset (Fin n)}
    (hs : i ≤ s.card) (hv : ∀ k ∈ s, v k ∈ N) :
    exteriorPower.ιMulti R n v ∈ N.exteriorPowerFiltration n i :=
  subset_span ⟨v, ⟨s, hs, hv⟩, rfl⟩

/-- A submodule of $`\bigwedge^n M` contains $`F^i \bigwedge^n M` as soon as it contains every wedge
of {lean}`n` vectors at least {lean}`i` of which lie in {lean}`N`. -/
theorem exteriorPowerFiltration_le_iff {n i : ℕ} {P : Submodule R (⋀[R]^n M)} :
    N.exteriorPowerFiltration n i ≤ P ↔ ∀ (v : Fin n → M) (s : Finset (Fin n)),
      i ≤ s.card → (∀ k ∈ s, v k ∈ N) → exteriorPower.ιMulti R n v ∈ P := by
  refine ⟨fun h v s hs hv ↦ h (ιMulti_mem_exteriorPowerFiltration hs hv), fun h ↦ ?_⟩
  rw [exteriorPowerFiltration, span_le]
  rintro - ⟨v, ⟨s, hs, hv⟩, rfl⟩
  exact h v s hs hv

variable (N)

/-- The extension filtration starts at the whole exterior power:
$`F^0 \bigwedge^n M = \bigwedge^n M`. -/
@[simp]
theorem exteriorPowerFiltration_zero (n : ℕ) : N.exteriorPowerFiltration n 0 = ⊤ := by
  rw [eq_top_iff, ← exteriorPower.ιMulti_span, span_le]
  rintro - ⟨v, rfl⟩
  exact ιMulti_mem_exteriorPowerFiltration (s := ∅) le_rfl (by simp)

/-- The extension filtration is decreasing: $`F^j \bigwedge^n M \le F^i \bigwedge^n M` for
$`i \le j`. -/
theorem exteriorPowerFiltration_antitone (n : ℕ) : Antitone (N.exteriorPowerFiltration n) :=
  fun _ _ hij ↦ exteriorPowerFiltration_le_iff.mpr fun _ _ hs hv ↦
    ιMulti_mem_exteriorPowerFiltration (hij.trans hs) hv

/-- A wedge of {lean}`n` vectors has at most {lean}`n` factors in {lean}`N`, so
$`F^i \bigwedge^n M = 0` for $`i > n`. -/
theorem exteriorPowerFiltration_eq_bot_of_lt {n i : ℕ} (h : n < i) :
    N.exteriorPowerFiltration n i = ⊥ := by
  refine eq_bot_iff.mpr (exteriorPowerFiltration_le_iff.mpr fun v s hs _ ↦ ?_)
  have := s.card_le_univ
  simp only [Fintype.card_fin] at this
  omega

/-- The extension filtration is monotone in the submodule. -/
theorem exteriorPowerFiltration_mono {N N' : Submodule R M} (h : N ≤ N') (n i : ℕ) :
    N.exteriorPowerFiltration n i ≤ N'.exteriorPowerFiltration n i :=
  exteriorPowerFiltration_le_iff.mpr fun _ _ hs hv ↦
    ιMulti_mem_exteriorPowerFiltration hs fun k hk ↦ h (hv k hk)

/-- For $`N = \top` every wedge of {lean}`n` vectors has {lean}`n` factors in $`N`, so
$`F^i \bigwedge^n M = \bigwedge^n M` for $`i \le n`. -/
theorem exteriorPowerFiltration_top {n i : ℕ} (h : i ≤ n) :
    (⊤ : Submodule R M).exteriorPowerFiltration n i = ⊤ := by
  rw [eq_top_iff, ← exteriorPower.ιMulti_span, span_le]
  rintro - ⟨v, rfl⟩
  exact ιMulti_mem_exteriorPowerFiltration (s := Finset.univ) (by simpa using h) (by simp)

/-- For $`N = 0` a wedge with a factor in $`N` vanishes, so $`F^i \bigwedge^n M = 0` for $`i > 0`.
-/
theorem exteriorPowerFiltration_bot {n i : ℕ} (h : 0 < i) :
    (⊥ : Submodule R M).exteriorPowerFiltration n i = ⊥ := by
  refine eq_bot_iff.mpr (exteriorPowerFiltration_le_iff.mpr fun v s hs hv ↦ ?_)
  obtain ⟨k, hk⟩ := Finset.card_pos.mp (h.trans_le hs)
  rw [mem_bot]
  exact AlternatingMap.map_coord_zero _ k ((mem_bot R).mp (hv k hk))

/-- Naturality of the extension filtration: a linear map $`g : M \to M_2` carrying {lean}`N` into
{lean}`N₂` carries $`F^i \bigwedge^n M` into $`F^i \bigwedge^n M_2`. -/
theorem map_exteriorPowerFiltration_le {M₂ : Type*} [AddCommGroup M₂] [Module R M₂]
    {N₂ : Submodule R M₂} (g : M →ₗ[R] M₂) (hg : ∀ x ∈ N, g x ∈ N₂) (n i : ℕ) :
    (N.exteriorPowerFiltration n i).map (exteriorPower.map n g) ≤
      N₂.exteriorPowerFiltration n i := by
  rw [map_le_iff_le_comap, exteriorPowerFiltration_le_iff]
  intro v s hs hv
  rw [mem_comap, exteriorPower.map_apply_ιMulti]
  exact ιMulti_mem_exteriorPowerFiltration hs fun k hk ↦ hg _ (hv k hk)

variable {N} in
/-- The extension filtration is multiplicative: the wedge product of $`x \in F^k \bigwedge^i M` and
$`y \in F^l \bigwedge^j M` lies in $`F^{k+l} \bigwedge^{i+j} M`. -/
theorem wedge_mem_exteriorPowerFiltration {i j k l : ℕ} {x : ⋀[R]^i M} {y : ⋀[R]^j M}
    (hx : x ∈ N.exteriorPowerFiltration i k) (hy : y ∈ N.exteriorPowerFiltration j l) :
    exteriorPower.wedge R M i j x y ∈ N.exteriorPowerFiltration (i + j) (k + l) := by
  rw [exteriorPowerFiltration] at hx hy
  induction hx, hy using Submodule.span_induction₂ with
  | mem_mem x y hx hy =>
    obtain ⟨u, ⟨s, hs, hu⟩, rfl⟩ := hx
    obtain ⟨w, ⟨t, ht, hw⟩, rfl⟩ := hy
    rw [exteriorPower.wedge_ιMulti]
    -- The factors of `Fin.append u w` indexed by `s` and by the shift of `t` lie in `N`.
    have hdisj : Disjoint (s.map (Fin.castAddEmb j)) (t.map (Fin.natAddEmb i)) := by
      simp only [Finset.disjoint_left, Finset.mem_map]
      rintro _ ⟨m, -, rfl⟩ ⟨m', -, hm'⟩
      exact absurd (congrArg Fin.val hm') (by simp; omega)
    refine ιMulti_mem_exteriorPowerFiltration
      (s := (s.map (Fin.castAddEmb j)).disjUnion (t.map (Fin.natAddEmb i)) hdisj) ?_ fun m hm ↦ ?_
    · rw [Finset.card_disjUnion, Finset.card_map, Finset.card_map]
      omega
    simp only [Finset.mem_disjUnion, Finset.mem_map] at hm
    rcases hm with ⟨m, hm, rfl⟩ | ⟨m, hm, rfl⟩
    · simpa using hu m hm
    · simpa using hw m hm
  | zero_left => simp
  | zero_right => rw [map_zero]; exact zero_mem _
  | add_left _ _ _ _ _ _ h h' => rw [map_add, LinearMap.add_apply]; exact add_mem h h'
  | add_right _ _ _ _ _ _ h h' => rw [map_add]; exact add_mem h h'
  | smul_left r _ _ _ _ h => rw [map_smul, LinearMap.smul_apply]; exact smul_mem _ r h
  | smul_right r _ _ _ _ h => rw [map_smul]; exact smul_mem _ r h

/-! ### The extension filtration as the image of the wedge product -/

section range

open ExteriorAlgebra

/-- A family of submodules of the exterior algebra that contains $`1` in index $`0`, is stable under
left multiplication by every vector, and is moved up one index by left multiplication by a vector
of {lean}`N`, contains in index $`i` every wedge with at least $`i` factors in {lean}`N`. -/
private theorem ιMulti_mem_of_forall_ι_mul_mem (S : ℕ → Submodule R (ExteriorAlgebra R M))
    (h0 : 1 ∈ S 0) (hall : ∀ (z : M) (i : ℕ), ∀ x ∈ S i, ι R z * x ∈ S i)
    (hN : ∀ z ∈ N, ∀ (i : ℕ), ∀ x ∈ S i, ι R z * x ∈ S (i + 1)) :
    ∀ {n : ℕ} (v : Fin n → M) (s : Finset (Fin n)), (∀ k ∈ s, v k ∈ N) →
      ιMulti R n v ∈ S s.card := by
  intro n
  induction n with
  | zero =>
    intro v s _
    rw [Finset.card_eq_zero.mpr (Finset.eq_empty_of_isEmpty s), ιMulti_zero_apply]
    exact h0
  | succ n ih =>
    intro v s hv
    classical
    rw [ιMulti_succ_apply]
    set t : Finset (Fin n) := s.preimage Fin.succ (Fin.succ_injective _).injOn
    have ht : ∀ k ∈ t, Matrix.vecTail v k ∈ N := fun k hk ↦ hv _ (Finset.mem_preimage.mp hk)
    have ht' : t = ({k | k.succ ∈ s} : Finset (Fin n)) := by
      ext k
      rw [Finset.mem_preimage, Finset.mem_filter, and_iff_right (Finset.mem_univ k)]
    have hcard : s.card = (if (0 : Fin (n + 1)) ∈ s then 1 else 0) + t.card := by
      rw [ht', ← Fin.card_filter_univ_succ' (· ∈ s), Finset.filter_mem_eq_inter,
        Finset.univ_inter]
    by_cases h0s : (0 : Fin (n + 1)) ∈ s
    · rw [show s.card = t.card + 1 by simp only [h0s, ite_true] at hcard; omega]
      exact hN _ (hv 0 h0s) _ _ (ih _ t ht)
    · rw [show s.card = t.card by simp only [h0s, ite_false] at hcard; omega]
      exact hall _ _ _ (ih _ t ht)

variable (f : M' →ₗ[R] M)

/-- The submodule $`f(\bigwedge^i M') \cdot \bigwedge M` of the exterior algebra of {lean}`M`. -/
private abbrev mulTop (i : ℕ) : Submodule R (ExteriorAlgebra R M) :=
  (⋀[R]^i M').map (ExteriorAlgebra.map f).toLinearMap * ⊤

private theorem one_mem_mulTop : (1 : ExteriorAlgebra R M) ∈ mulTop f 0 := by
  rw [← mul_one (1 : ExteriorAlgebra R M)]
  exact mul_mem_mul ⟨1, SetLike.GradedOne.one_mem, by simp⟩ mem_top

/-- $`f(\bigwedge^i M') \cdot \bigwedge M` lies in a submodule {lean}`P` exactly when every product
$`f(a) \cdot b` with $`a \in \bigwedge^i M'` does. -/
private theorem mulTop_le_iff {i : ℕ} {P : Submodule R (ExteriorAlgebra R M)} :
    mulTop f i ≤ P ↔ ∀ a ∈ ⋀[R]^i M', ∀ b, ExteriorAlgebra.map f a * b ∈ P := by
  simp only [mulTop, Submodule.mul_le, mem_map, mem_top, forall_const, forall_exists_index,
    and_imp, forall_apply_eq_imp_iff₂, AlgHom.toLinearMap_apply]

private theorem ι_mul_mem_mulTop (z : M) (i : ℕ) (x : ExteriorAlgebra R M)
    (hx : x ∈ mulTop f i) : ι R z * x ∈ mulTop f i := by
  refine (mulTop_le_iff f (P := (mulTop f i).comap (LinearMap.mulLeft R (ι R z)))).mpr
    (fun a ha b ↦ ?_) hx
  rw [mem_comap, LinearMap.mulLeft_apply, ← mul_assoc,
    TauCeti.ExteriorAlgebra.mul_eq_neg_one_pow_smul_mul_of_mem
    (TauCeti.ExteriorAlgebra.ι_mem_exteriorPower_one z)
    (f.exteriorAlgebra_map_mem_exteriorPower ha), smul_mul_assoc, mul_assoc]
  exact smul_mem _ _ (mul_mem_mul ⟨a, ha, rfl⟩ mem_top)

private theorem ι_mul_mem_mulTop_succ (y : M') (i : ℕ) (x : ExteriorAlgebra R M)
    (hx : x ∈ mulTop f i) : ι R (f y) * x ∈ mulTop f (i + 1) := by
  refine (mulTop_le_iff f (P := (mulTop f (i + 1)).comap (LinearMap.mulLeft R (ι R (f y))))).mpr
    (fun a ha b ↦ ?_) hx
  rw [mem_comap, LinearMap.mulLeft_apply, ← mul_assoc, ← ExteriorAlgebra.map_apply_ι, ← map_mul]
  exact mul_mem_mul ⟨_, TauCeti.ExteriorAlgebra.ι_mul_mem_exteriorPower y ha, rfl⟩ mem_top

/-- Every wedge of {lean}`n` vectors whose factors indexed by {lean}`s` lie in the range of
{lean}`f` belongs to $`f(\bigwedge^k M') \cdot \bigwedge M` for $`k` equal to {lean}`s.card`. -/
private theorem ιMulti_mem_mulTop {n : ℕ} (v : Fin n → M) (s : Finset (Fin n))
    (hv : ∀ k ∈ s, v k ∈ LinearMap.range f) : ιMulti R n v ∈ mulTop f s.card :=
  ιMulti_mem_of_forall_ι_mul_mem (N := LinearMap.range f) (mulTop f) (one_mem_mulTop f)
    (ι_mul_mem_mulTop f) (fun _ hz i x hx ↦ by
      obtain ⟨y, rfl⟩ := hz
      exact ι_mul_mem_mulTop_succ f y i x hx) v s hv

/-- Every wedge of {lean}`n` vectors at least {lean}`i` of which lie in the range of {lean}`f`
belongs to $`f(\bigwedge^i M') \cdot \bigwedge M`. -/
private theorem ιMulti_mem_mulTop_of_le {n i : ℕ} {v : Fin n → M} {s : Finset (Fin n)}
    (hs : i ≤ s.card) (hv : ∀ k ∈ s, v k ∈ LinearMap.range f) : ιMulti R n v ∈ mulTop f i := by
  obtain ⟨t, hts, rfl⟩ := Finset.exists_subset_card_eq hs
  exact ιMulti_mem_mulTop f v t fun k hk ↦ hv k (hts hk)

/-- The degree-$`(i + j)` part of an element of $`f(\bigwedge^i M') \cdot \bigwedge M` is a wedge
product $`f a \land b` with $`a \in \bigwedge^i M'` and $`b \in \bigwedge^j M`. -/
private theorem proj_mem_range_of_mem_mulTop (i j : ℕ) (x : ExteriorAlgebra R M)
    (hx : x ∈ mulTop f i) :
    TauCeti.homogeneousProj (fun k ↦ ⋀[R]^k M) (i + j) x ∈
      LinearMap.range (f.exteriorPowerWedge i j) := by
  refine (mulTop_le_iff f (P := (LinearMap.range (f.exteriorPowerWedge i j)).comap
    (TauCeti.homogeneousProj (fun k ↦ ⋀[R]^k M) (i + j)))).mpr (fun a ha b ↦ ?_) hx
  refine ⟨⟨a, ha⟩ ⊗ₜ TauCeti.homogeneousProj (fun k ↦ ⋀[R]^k M) j b, Subtype.ext ?_⟩
  rw [LinearMap.coe_exteriorPowerWedge_tmul, TauCeti.homogeneousProj_apply,
    TauCeti.homogeneousProj_apply,
    DirectSum.coe_decompose_mul_of_left_mem_of_le (fun i ↦ ⋀[R]^i M)
      (f.exteriorAlgebra_map_mem_exteriorPower ha) (Nat.le_add_right _ _),
    Nat.add_sub_cancel_left]

/-- The extension filtration of $`N = \operatorname{range} f` is multiplicative: the wedge product
$`f a \land b` of $`a \in \bigwedge^i M'` and $`b \in F^k \bigwedge^j M` lies in
$`F^{i+k} \bigwedge^{i+j} M`. -/
theorem _root_.LinearMap.exteriorPowerWedge_tmul_mem_exteriorPowerFiltration {i j k : ℕ}
    (a : ⋀[R]^i M') {b : ⋀[R]^j M} (hb : b ∈ (LinearMap.range f).exteriorPowerFiltration j k) :
    f.exteriorPowerWedge i j (a ⊗ₜ b) ∈
      (LinearMap.range f).exteriorPowerFiltration (i + j) (i + k) := by
  -- Every factor of a wedge in the image of `⋀ⁱ f` lies in `range f`.
  have ha : exteriorPower.map i f a ∈ (LinearMap.range f).exteriorPowerFiltration i i :=
    map_exteriorPowerFiltration_le ⊤ f (fun x _ ↦ LinearMap.mem_range_self f x) i i
      (mem_map_of_mem (by simp [exteriorPowerFiltration_top le_rfl]))
  simpa [LinearMap.exteriorPowerWedge] using wedge_mem_exteriorPowerFiltration ha hb

/-- The extension filtration of the range of $`f : M' \to M` is the image of the wedge product:
$`F^i \bigwedge^{i+j} M` is the image of
$`\bigwedge^i M' \otimes \bigwedge^j M \to \bigwedge^{i+j} M`, $`a \otimes b \mapsto f a \land b`.
-/
theorem exteriorPowerFiltration_range_eq_range (i j : ℕ) :
    (LinearMap.range f).exteriorPowerFiltration (i + j) i =
      LinearMap.range (f.exteriorPowerWedge i j) := by
  apply le_antisymm
  · rw [exteriorPowerFiltration_le_iff]
    intro v s hs hv
    have := proj_mem_range_of_mem_mulTop f i j _ (ιMulti_mem_mulTop_of_le f hs hv)
    rwa [← exteriorPower.ιMulti_apply_coe,
      TauCeti.homogeneousProj_apply_of_mem (fun k ↦ ⋀[R]^k M)
        (exteriorPower.ιMulti R (i + j) v).property] at this
  · rw [LinearMap.range_eq_map, ← TensorProduct.span_tmul_eq_top, map_span_le]
    rintro - ⟨a, b, rfl⟩
    simpa using f.exteriorPowerWedge_tmul_mem_exteriorPowerFiltration (k := 0) a (by simp)

end range

end Submodule

/-! ### The split case -/

namespace TauCeti

namespace exteriorPower

open Submodule

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- A wedge product $`a \land b` of $`a \in \bigwedge^p M` and $`b \in \bigwedge^q N` lies in the
{lean}`p`th step of the extension filtration of the first factor of $`M \times N`. -/
theorem wedgeTensor_mem_exteriorPowerFiltration (p q n : ℕ) (h : p + q = n)
    (t : ⋀[R]^p M ⊗[R] ⋀[R]^q N) :
    wedgeTensor R M N p q n h t ∈
      (LinearMap.range (LinearMap.inl R M N)).exteriorPowerFiltration n p := by
  subst h
  rw [exteriorPowerFiltration_range_eq_range]
  have hcomp : (LinearMap.inl R M N).exteriorPowerWedge p q ∘ₗ
        TensorProduct.map LinearMap.id (_root_.exteriorPower.map q (LinearMap.inr R M N)) =
      wedgeTensor R M N p q (p + q) rfl :=
    TensorProduct.ext' fun a b ↦ Subtype.ext (by simp)
  exact ⟨_, LinearMap.congr_fun hcomp t⟩

/-- In the exterior algebra of $`M \times N`, the bidegree-$`(k, m)` component of $`a \land y`, for
$`a \in \bigwedge^p M` and any {lean}`y`, vanishes when $`k < p`. -/
private theorem map_proj_prodEquivTensor_map_inl_mul {p k : ℕ} (hk : k < p) (m : ℕ)
    {a : ExteriorAlgebra R M} (ha : a ∈ ⋀[R]^p M) (y : ExteriorAlgebra R (M × N)) :
    TensorProduct.map (homogeneousProj (fun i ↦ ⋀[R]^i M) k)
        (homogeneousProj (fun i ↦ ⋀[R]^i N) m) ((GradedTensorProduct.of R _ _).symm
      (ExteriorAlgebra.prodEquivTensor R M N
        (ExteriorAlgebra.map (LinearMap.inl R M N) a * y))) = 0 := by
  have hinl :
      ExteriorAlgebra.prodEquivTensor R M N (ExteriorAlgebra.map (LinearMap.inl R M N) a) =
        a ᵍ⊗ₜ[R] (1 : ExteriorAlgebra R N) := by
    rw [← AlgEquiv.apply_symm_apply (ExteriorAlgebra.prodEquivTensor R M N) (a ᵍ⊗ₜ[R] 1),
      ExteriorAlgebra.prodEquivTensor_symm_tmul, map_one, mul_one]
  rw [map_mul, hinl]
  generalize ExteriorAlgebra.prodEquivTensor R M N y = Y
  obtain ⟨Y, rfl⟩ := (GradedTensorProduct.of R (fun i ↦ ⋀[R]^i M) (fun i ↦ ⋀[R]^i N)).surjective Y
  induction Y using TensorProduct.inductionOn with
  | add Y Y' hY hY' => rw [map_add, mul_add, map_add, map_add, hY, hY', add_zero]
  | tmul c d =>
    induction c using DirectSum.Decomposition.inductionOn (fun i ↦ ⋀[R]^i M) with
    | zero => simp
    | add c c' hc hc' => rw [TensorProduct.add_tmul, map_add, mul_add, map_add, map_add, hc, hc',
        add_zero]
    | @homogeneous q c =>
      have hac : a * c ∈ ⋀[R]^(p + q) M := SetLike.mul_mem_graded ha c.property
      have hproj : homogeneousProj (fun i ↦ ⋀[R]^i M) k (a * c) = 0 :=
        homogeneousProj_apply_of_mem_ne (fun i ↦ ⋀[R]^i M) hac (by omega)
      rw [← GradedTensorProduct.tmul, GradedTensorProduct.tmul_one_mul_coe_tmul,
        GradedTensorProduct.tmul, GradedTensorProduct.of_symm_of, TensorProduct.map_tmul, hproj,
        TensorProduct.zero_tmul]

/-- *The ordered split comparison.* For the first factor of $`M \times N`, an element {lean}`x` of
$`\bigwedge^n (M \times N)` lies in the extension filtration $`F^i` exactly when the components of
$`\operatorname{prodEquivTensor}(x) \in \bigoplus_k \bigwedge^k M \otimes \bigwedge^{n-k} N` of
index $`k < i` vanish. Thus $`F^i` corresponds to the summands
$`\bigwedge^k M \otimes \bigwedge^{n-k} N` with $`k \ge i`. -/
theorem mem_exteriorPowerFiltration_range_inl_iff {n i : ℕ} {x : ⋀[R]^n (M × N)} :
    x ∈ (LinearMap.range (LinearMap.inl R M N)).exteriorPowerFiltration n i ↔
      ∀ k : Fin (n + 1), (k : ℕ) < i → prodEquivTensor R M N n x k = 0 := by
  constructor
  · intro hx k hk
    suffices (LinearMap.range (LinearMap.inl R M N)).exteriorPowerFiltration n i ≤
        LinearMap.ker (DirectSum.component R _ _ k ∘ₗ (prodEquivTensor R M N n).toLinearMap) from
      this hx
    rw [exteriorPowerFiltration_le_iff]
    intro v s hs hv
    have hmem := Submodule.ιMulti_mem_mulTop_of_le (LinearMap.inl R M N) hs hv
    rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      ← DirectSum.apply_eq_component, prodEquivTensor_apply, _root_.exteriorPower.ιMulti_apply_coe]
    have key : Submodule.mulTop (LinearMap.inl R M N) i ≤ LinearMap.ker
        (TensorProduct.map (homogeneousProj (fun i ↦ ⋀[R]^i M) k)
            (homogeneousProj (fun i ↦ ⋀[R]^i N) (n - k)) ∘ₗ
          (GradedTensorProduct.of R (fun i ↦ ⋀[R]^i M) (fun i ↦ ⋀[R]^i N)).symm.toLinearMap ∘ₗ
          (ExteriorAlgebra.prodEquivTensor R M N).toLinearMap) :=
      (Submodule.mulTop_le_iff _).mpr fun a ha b ↦ map_proj_prodEquivTensor_map_inl_mul hk _ ha b
    simpa only [LinearMap.mem_ker, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      AlgEquiv.toLinearMap_apply] using key hmem
  · intro hx
    rw [← (prodEquivTensor R M N n).symm_apply_apply x,
      ← DirectSum.sum_univ_of (prodEquivTensor R M N n x), map_sum]
    refine Submodule.sum_mem _ fun k _ ↦ ?_
    by_cases hk : (k : ℕ) < i
    · rw [hx k hk, map_zero, map_zero]
      exact zero_mem _
    · rw [← DirectSum.lof_eq_of R, prodEquivTensor_symm_lof]
      exact exteriorPowerFiltration_antitone _ _ (not_lt.mp hk)
        (wedgeTensor_mem_exteriorPowerFiltration _ _ _ _ _)

/-- The inverse of the exterior sum comparison carries the summand
$`\bigwedge^i M \otimes \bigwedge^{n-i} N` into the {lean}`i`th step of the extension filtration of
the first factor. -/
theorem prodEquivTensor_symm_lof_mem_exteriorPowerFiltration (n : ℕ) (i : Fin (n + 1))
    (t : ⋀[R]^(i : ℕ) M ⊗[R] ⋀[R]^(n - i) N) :
    (prodEquivTensor R M N n).symm (DirectSum.lof R _ _ i t) ∈
      (LinearMap.range (LinearMap.inl R M N)).exteriorPowerFiltration n i := by
  rw [prodEquivTensor_symm_lof]
  exact wedgeTensor_mem_exteriorPowerFiltration _ _ _ _ _

/-- The {lean}`i`th component of the exterior sum comparison, restricted to the {lean}`i`th step
$`F^i` of the extension filtration of the first factor of $`M \times N`. It is surjective
({forward}`prodFiltrationComponent_surjective`) with kernel $`F^{i+1}`
({forward}`ker_prodFiltrationComponent`). -/
def prodFiltrationComponent (n : ℕ) (i : Fin (n + 1)) :
    (LinearMap.range (LinearMap.inl R M N)).exteriorPowerFiltration n i →ₗ[R]
      ⋀[R]^(i : ℕ) M ⊗[R] ⋀[R]^(n - i) N :=
  DirectSum.component R _ _ i ∘ₗ (prodEquivTensor R M N n).toLinearMap ∘ₗ Submodule.subtype _

/-- {name}`prodFiltrationComponent` is the {lean}`i`th component of the exterior sum comparison. -/
@[simp]
theorem prodFiltrationComponent_apply (n : ℕ) (i : Fin (n + 1))
    (x : (LinearMap.range (LinearMap.inl R M N)).exteriorPowerFiltration n i) :
    prodFiltrationComponent n i x = prodEquivTensor R M N n x i :=
  (rfl)

/-- {name}`prodFiltrationComponent` sends the wedge product of
$`t \in \bigwedge^i M \otimes \bigwedge^{n-i} N` back to {lean}`t`. -/
theorem prodFiltrationComponent_prodEquivTensor_symm_lof (n : ℕ) (i : Fin (n + 1))
    (t : ⋀[R]^(i : ℕ) M ⊗[R] ⋀[R]^(n - i) N) :
    prodFiltrationComponent n i
      ⟨_, prodEquivTensor_symm_lof_mem_exteriorPowerFiltration n i t⟩ = t := by
  rw [prodFiltrationComponent_apply, LinearEquiv.apply_symm_apply, DirectSum.lof_eq_of,
    DirectSum.of_eq_same]

/-- {name}`prodFiltrationComponent` maps $`F^i` onto $`\bigwedge^i M \otimes \bigwedge^{n-i} N`. -/
theorem prodFiltrationComponent_surjective (n : ℕ) (i : Fin (n + 1)) :
    Function.Surjective (prodFiltrationComponent (R := R) (M := M) (N := N) n i) := fun t ↦
  ⟨_, prodFiltrationComponent_prodEquivTensor_symm_lof n i t⟩

/-- The kernel of {name}`prodFiltrationComponent` on $`F^i` is $`F^{i+1}`. -/
theorem ker_prodFiltrationComponent (n : ℕ) (i : Fin (n + 1)) :
    LinearMap.ker (prodFiltrationComponent (R := R) (M := M) (N := N) n i) =
      ((LinearMap.range (LinearMap.inl R M N)).exteriorPowerFiltration n ((i : ℕ) + 1)).comap
        ((LinearMap.range (LinearMap.inl R M N)).exteriorPowerFiltration n i).subtype := by
  ext x
  have hx := mem_exteriorPowerFiltration_range_inl_iff.mp x.property
  rw [LinearMap.mem_ker, prodFiltrationComponent_apply, Submodule.mem_comap,
    Submodule.subtype_apply, mem_exteriorPowerFiltration_range_inl_iff]
  refine ⟨fun h k hk ↦ ?_, fun h ↦ h i (Nat.lt_succ_self _)⟩
  rcases (Nat.lt_succ_iff.mp hk).lt_or_eq with hk | hk
  · exact hx k hk
  · rwa [Fin.ext hk]

/-- The wedge product $`\bigwedge^p M \otimes \bigwedge^q N \to \bigwedge^n (M \times N)` meets the
step $`F^{p+1}` of the extension filtration of the first factor only in zero. -/
theorem wedgeTensor_mem_exteriorPowerFiltration_succ_iff {p q n : ℕ} (h : p + q = n)
    {t : ⋀[R]^p M ⊗[R] ⋀[R]^q N} :
    wedgeTensor R M N p q n h t ∈
        (LinearMap.range (LinearMap.inl R M N)).exteriorPowerFiltration n (p + 1) ↔ t = 0 := by
  obtain rfl : q = n - p := by omega
  refine ⟨fun ht ↦ ?_, fun ht ↦ by simp [ht]⟩
  -- The `p`th component of the exterior sum comparison recovers `t`, and vanishes on `Fᵖ⁺¹`.
  have hp : p < n + 1 := by omega
  have e : wedgeTensor R M N p (n - p) n h t =
      (prodEquivTensor R M N n).symm (DirectSum.lof R _ _ ⟨p, hp⟩ t) :=
    (prodEquivTensor_symm_lof n ⟨p, hp⟩ t).symm
  rw [e, mem_exteriorPowerFiltration_range_inl_iff] at ht
  simpa using ht ⟨p, hp⟩ (Nat.lt_succ_self p)

/-! ### The kernel of an exterior power of a surjection -/

variable {M'' : Type*} [AddCommGroup M''] [Module R M'']

/-- *The kernel of an exterior power of a surjection.* For a surjective linear map {lean}`g`, the
kernel of $`\bigwedge^n g` is the first step $`F^1 \bigwedge^n M` of the extension filtration of
$`\ker g`: it is spanned by the wedges with a factor in $`\ker g`. -/
theorem ker_map_of_surjective {g : M →ₗ[R] M''} (hg : Function.Surjective g) (n : ℕ) :
    LinearMap.ker (_root_.exteriorPower.map n g) =
      (LinearMap.ker g).exteriorPowerFiltration n 1 := by
  set F := (LinearMap.ker g).exteriorPowerFiltration n 1
  refine le_antisymm (fun x hx ↦ ?_) ?_
  · -- The quotient map `⋀ⁿ M → ⋀ⁿ M ⧸ F` kills every wedge with a factor in `ker g`, so it factors
    -- through `M ⧸ ker g ≃ M''`, giving a left inverse `⋀ⁿ M'' → ⋀ⁿ M ⧸ F` of `⋀ⁿ g` modulo `F`.
    have hα : F.mkQ.compAlternatingMap (_root_.exteriorPower.ιMulti R n) ∈
        (LinearMap.ker g).conormalForms (Fin n) (⋀[R]^n M ⧸ F) := by
      classical
      refine mem_conormalForms.mpr fun v k hk ↦ ?_
      simpa [Quotient.mk_eq_zero] using
        ιMulti_mem_exteriorPowerFiltration (s := {k}) (by simp) (by simpa using hk)
    obtain ⟨β, hβ⟩ := exists_compLinearMap_mkQ_eq hα
    have key : _root_.exteriorPower.alternatingMapLinearEquiv
        (β.compLinearMap (g.quotKerEquivOfSurjective hg).symm.toLinearMap) ∘ₗ
          _root_.exteriorPower.map n g = F.mkQ := by
      refine _root_.exteriorPower.linearMap_ext (AlternatingMap.ext fun v ↦ ?_)
      simp [← hβ, Function.comp_def]
    simpa [LinearMap.mem_ker.mp hx] using (LinearMap.congr_fun key x).symm
  · rw [exteriorPowerFiltration_le_iff]
    intro v s hs hv
    obtain ⟨k, hk⟩ := Finset.card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one hs)
    rw [LinearMap.mem_ker, _root_.exteriorPower.map_apply_ιMulti]
    exact AlternatingMap.map_coord_zero _ k (LinearMap.mem_ker.mp (hv k hk))

end exteriorPower

end TauCeti

/-! ### The graded pieces for an exact sequence -/

namespace Function.Exact

open Submodule

variable {R M M' M'' : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup M']
  [Module R M'] [AddCommGroup M''] [Module R M''] {f : M' →ₗ[R] M} {g : M →ₗ[R] M''}

/-- Two lifts to $`\bigwedge^j M` of the same element of $`\bigwedge^j M''` have the same wedge
product with $`f(a)` modulo $`F^{i+1}`. -/
private theorem mk_exteriorPowerWedge_tmul_eq (hfg : Function.Exact f g)
    (hg : Function.Surjective g) {i j : ℕ} (a : ⋀[R]^i M') {b b' : ⋀[R]^j M}
    (h : exteriorPower.map j g b = exteriorPower.map j g b') :
    (Submodule.Quotient.mk (f.exteriorPowerWedge i j (a ⊗ₜ b)) :
        ⋀[R]^(i + j) M ⧸ (LinearMap.range f).exteriorPowerFiltration (i + j) (i + 1)) =
      Submodule.Quotient.mk (f.exteriorPowerWedge i j (a ⊗ₜ b')) := by
  rw [Submodule.Quotient.eq, ← map_sub, ← TensorProduct.tmul_sub]
  refine f.exteriorPowerWedge_tmul_mem_exteriorPowerFiltration a ?_
  rw [← hfg.linearMap_ker_eq, ← TauCeti.exteriorPower.ker_map_of_surjective hg]
  simp [h]

/-- The canonical map $`\bigwedge^i M' \otimes \bigwedge^j M'' \to \bigwedge^{i+j} M / F^{i+1}` of
the exterior-power extension filtration $`F^k` of the image of {lean}`M'`, for an exact sequence
$`M' \to M \to M'' \to 0`. It sends $`a \otimes g b` to the class of $`f a \land b`
({forward}`exteriorPowerGradedMap_tmul_map`) and its range is the image of $`F^i`
({forward}`range_exteriorPowerGradedMap`). When {lean}`f` is injective and {lean}`M''` is projective
the map is injective, so it identifies $`\bigwedge^i M' \otimes \bigwedge^j M''` with the graded
piece $`F^i / F^{i+1}` ({forward}`exteriorPowerGradedEquiv`). -/
def exteriorPowerGradedMap (hfg : Function.Exact f g) (hg : Function.Surjective g) (i j : ℕ) :
    ⋀[R]^i M' ⊗[R] ⋀[R]^j M'' →ₗ[R]
      ⋀[R]^(i + j) M ⧸ (LinearMap.range f).exteriorPowerFiltration (i + j) (i + 1) :=
  -- Lift along a set-theoretic section `σ` of `⋀ʲ g`; the result does not depend on the lift.
  let σ := Function.surjInv (exteriorPower.map_surjective (n := j) hg)
  have hσ (c : ⋀[R]^j M'') : exteriorPower.map j g (σ c) = c := Function.surjInv_eq _ c
  TensorProduct.lift <| LinearMap.mk₂ R
    (fun a c ↦ Submodule.Quotient.mk (f.exteriorPowerWedge i j (a ⊗ₜ σ c)))
    (fun a a' c ↦ by simp [TensorProduct.add_tmul])
    (fun r a c ↦ by simp [← TensorProduct.smul_tmul'])
    (fun a c c' ↦ by
      rw [← Submodule.Quotient.mk_add, ← map_add, ← TensorProduct.tmul_add]
      exact mk_exteriorPowerWedge_tmul_eq hfg hg a (by simp [hσ]))
    (fun r a c ↦ by
      rw [← Submodule.Quotient.mk_smul, ← map_smul, ← TensorProduct.tmul_smul]
      exact mk_exteriorPowerWedge_tmul_eq hfg hg a (by simp [hσ]))

/-- The canonical map of the graded pieces sends $`a \otimes g b` to the class of $`f a \land b`. -/
@[simp]
theorem exteriorPowerGradedMap_tmul_map (hfg : Function.Exact f g) (hg : Function.Surjective g)
    {i j : ℕ} (a : ⋀[R]^i M') (b : ⋀[R]^j M) :
    hfg.exteriorPowerGradedMap hg i j (a ⊗ₜ exteriorPower.map j g b) =
      Submodule.Quotient.mk (f.exteriorPowerWedge i j (a ⊗ₜ b)) := by
  simp only [exteriorPowerGradedMap, TensorProduct.lift.tmul, LinearMap.mk₂_apply]
  exact mk_exteriorPowerWedge_tmul_eq hfg hg a (Function.surjInv_eq _ _)

/-- The canonical map of the graded pieces, composed with $`\bigwedge^i M' \otimes \bigwedge^j g`,
is the wedge product followed by the quotient map. This characterizes it, since
$`\bigwedge^i M' \otimes \bigwedge^j g` is surjective. -/
theorem exteriorPowerGradedMap_comp_lTensor (hfg : Function.Exact f g)
    (hg : Function.Surjective g) (i j : ℕ) :
    hfg.exteriorPowerGradedMap hg i j ∘ₗ (exteriorPower.map j g).lTensor (⋀[R]^i M') =
      mkQ _ ∘ₗ f.exteriorPowerWedge i j :=
  TensorProduct.ext' fun a b ↦ by simp

/-- The range of the canonical map of the graded pieces is the image of $`F^i \bigwedge^{i+j} M` in
$`\bigwedge^{i+j} M / F^{i+1}`. -/
theorem range_exteriorPowerGradedMap (hfg : Function.Exact f g) (hg : Function.Surjective g)
    (i j : ℕ) :
    LinearMap.range (hfg.exteriorPowerGradedMap hg i j) =
      ((LinearMap.range f).exteriorPowerFiltration (i + j) i).map (mkQ _) := by
  rw [← LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr
      (LinearMap.lTensor_surjective _ (exteriorPower.map_surjective hg))),
    exteriorPowerGradedMap_comp_lTensor, LinearMap.range_comp,
    exteriorPowerFiltration_range_eq_range]

/-- *The graded pieces of the exterior-power extension filtration.* For a short exact sequence
$`0 \to M' \to M \to M'' \to 0` with {lean}`M''` projective, the canonical map
$`\bigwedge^i M' \otimes \bigwedge^j M'' \to \bigwedge^{i+j} M / F^{i+1}` is injective. -/
theorem exteriorPowerGradedMap_injective [Module.Projective R M''] (hfg : Function.Exact f g)
    (hf : Function.Injective f) (hg : Function.Surjective g) (i j : ℕ) :
    Function.Injective (hfg.exteriorPowerGradedMap hg i j) := by
  -- Split the sequence by `e : M ≃ M' × M''`, with `f = e⁻¹ ∘ inl` and `g = snd ∘ e`.
  obtain ⟨l, hl⟩ := Module.projective_lifting_property g LinearMap.id hg
  obtain ⟨e, hfe, hge⟩ := hfg.splitSurjectiveEquiv hf ⟨l, hl⟩
  set s := e.symm.toLinearMap ∘ₗ LinearMap.inr R M' M''
  have hs : g ∘ₗ s = LinearMap.id := by rw [hge]; ext; simp [s]
  have he : e.toLinearMap ∘ₗ f = LinearMap.inl R M' M'' ∘ₗ LinearMap.id := by rw [hfe]; ext <;> simp
  have hes (c : ⋀[R]^j M'') : exteriorPower.map j e.toLinearMap (exteriorPower.map j s c) =
      exteriorPower.map j (LinearMap.inr R M' M'') c := by
    rw [← LinearMap.comp_apply, ← exteriorPower.map_comp]
    congr 2
    ext <;> simp [s]
  -- Under `e`, the wedge product of `f a` with the lift `s c` of `c` is `wedgeTensor (a ⊗ c)`.
  have key : exteriorPower.map (i + j) e.toLinearMap ∘ₗ f.exteriorPowerWedge i j ∘ₗ
      (exteriorPower.map j s).lTensor _ = TauCeti.exteriorPower.wedgeTensor R M' M'' i j _ rfl := by
    rw [← LinearMap.comp_assoc, LinearMap.map_comp_exteriorPowerWedge he]
    refine TensorProduct.ext' fun a c ↦ ?_
    simp only [LinearMap.comp_apply, LinearMap.lTensor_tmul, TensorProduct.map_tmul,
      exteriorPower.map_id, LinearMap.id_apply, hes]
    exact Subtype.ext (by simp)
  rw [injective_iff_map_eq_zero]
  intro t ht
  -- If `t` maps to zero, the wedge product of its lift along `⋀ⁱ M' ⊗ ⋀ʲ s` lies in `Fⁱ⁺¹`.
  have hlift : (exteriorPower.map j g).lTensor _ ((exteriorPower.map j s).lTensor (⋀[R]^i M') t) =
      t := by
    simp [← LinearMap.lTensor_comp_apply, ← exteriorPower.map_comp, hs]
  have hu : f.exteriorPowerWedge i j ((exteriorPower.map j s).lTensor _ t) ∈
      (LinearMap.range f).exteriorPowerFiltration (i + j) (i + 1) := by
    simpa [hlift, ht] using (LinearMap.congr_fun (hfg.exteriorPowerGradedMap_comp_lTensor hg i j)
      ((exteriorPower.map j s).lTensor _ t)).symm
  -- So its image `wedgeTensor t` under `e` lies in `Fⁱ⁺¹` for the first factor, and `t = 0`.
  refine (TauCeti.exteriorPower.wedgeTensor_mem_exteriorPowerFiltration_succ_iff rfl).mp ?_
  rw [← key, LinearMap.comp_apply, LinearMap.comp_apply]
  exact map_exteriorPowerFiltration_le (LinearMap.range f) e.toLinearMap
    (N₂ := LinearMap.range (LinearMap.inl R M' M''))
    (fun _ ⟨y, hy⟩ ↦ ⟨y, by simpa [hy] using (LinearMap.congr_fun he y).symm⟩) (i + j) (i + 1)
    (mem_map_of_mem hu)

/-- *The canonical graded-piece isomorphism.* For a short exact sequence
$`0 \to M' \to M \to M'' \to 0` with {lean}`M''` projective,
$`\bigwedge^i M' \otimes \bigwedge^j M''` is isomorphic to the graded piece $`F^i / F^{i+1}` of the
exterior-power extension filtration of $`\bigwedge^{i+j} M`, realized as the image of $`F^i` in
$`\bigwedge^{i+j} M / F^{i+1}`. It sends $`a \otimes g b` to the class of $`f a \land b`. -/
def exteriorPowerGradedEquiv [Module.Projective R M''] (hfg : Function.Exact f g)
    (hf : Function.Injective f) (hg : Function.Surjective g) (i j : ℕ) :
    ⋀[R]^i M' ⊗[R] ⋀[R]^j M'' ≃ₗ[R] ((LinearMap.range f).exteriorPowerFiltration (i + j) i).map
      ((LinearMap.range f).exteriorPowerFiltration (i + j) (i + 1)).mkQ :=
  (LinearEquiv.ofInjective _ (hfg.exteriorPowerGradedMap_injective hf hg i j)).trans
    (LinearEquiv.ofEq _ _ (hfg.range_exteriorPowerGradedMap hg i j))

/-- The canonical graded-piece isomorphism is the canonical map of the graded pieces. -/
@[simp]
theorem coe_exteriorPowerGradedEquiv_apply [Module.Projective R M''] (hfg : Function.Exact f g)
    (hf : Function.Injective f) (hg : Function.Surjective g) {i j : ℕ}
    (t : ⋀[R]^i M' ⊗[R] ⋀[R]^j M'') :
    (hfg.exteriorPowerGradedEquiv hf hg i j t : ⋀[R]^(i + j) M ⧸ _) =
      hfg.exteriorPowerGradedMap hg i j t := by
  simp [exteriorPowerGradedEquiv]

/-- The component $`F^i \bigwedge^{i+j} M \to \bigwedge^i M' \otimes \bigwedge^j M''` of the
exterior-power extension filtration of a short exact sequence $`0 \to M' \to M \to M'' \to 0` with
{lean}`M''` projective. It sends $`x` to the unique $`t` whose image under the canonical map of the
graded pieces is the class of $`x` ({forward}`exteriorPowerGradedComponent_eq_iff`), so it sends
$`f a \land b` to $`a \otimes g b`
({forward}`exteriorPowerGradedComponent_exteriorPowerWedge_tmul`). It is surjective
({forward}`exteriorPowerGradedComponent_surjective`), and its kernel is $`F^{i+1}`
({forward}`ker_exteriorPowerGradedComponent`). It is the canonical analogue, defined without
choosing a splitting, of {name}`TauCeti.exteriorPower.prodFiltrationComponent`. -/
def exteriorPowerGradedComponent [Module.Projective R M''] (hfg : Function.Exact f g)
    (hf : Function.Injective f) (hg : Function.Surjective g) (i j : ℕ) :
    (LinearMap.range f).exteriorPowerFiltration (i + j) i →ₗ[R] ⋀[R]^i M' ⊗[R] ⋀[R]^j M'' :=
  (hfg.exteriorPowerGradedEquiv hf hg i j).symm.toLinearMap ∘ₗ (mkQ _).submoduleMap _

/-- The canonical map of the graded pieces sends the component of $`x \in F^i` to the class of
{lean}`x`. -/
@[simp]
theorem exteriorPowerGradedMap_exteriorPowerGradedComponent [Module.Projective R M'']
    (hfg : Function.Exact f g) (hf : Function.Injective f) (hg : Function.Surjective g) {i j : ℕ}
    (x : (LinearMap.range f).exteriorPowerFiltration (i + j) i) :
    hfg.exteriorPowerGradedMap hg i j (hfg.exteriorPowerGradedComponent hf hg i j x) =
      Submodule.Quotient.mk (x : ⋀[R]^(i + j) M) := by
  rw [← coe_exteriorPowerGradedEquiv_apply hfg hf, exteriorPowerGradedComponent]
  simp

/-- The component of $`x \in F^i` is the unique {lean}`t` whose image under the canonical map of the
graded pieces is the class of {lean}`x`. -/
theorem exteriorPowerGradedComponent_eq_iff [Module.Projective R M''] (hfg : Function.Exact f g)
    (hf : Function.Injective f) (hg : Function.Surjective g) {i j : ℕ}
    {x : (LinearMap.range f).exteriorPowerFiltration (i + j) i}
    {t : ⋀[R]^i M' ⊗[R] ⋀[R]^j M''} :
    hfg.exteriorPowerGradedComponent hf hg i j x = t ↔
      hfg.exteriorPowerGradedMap hg i j t = Submodule.Quotient.mk (x : ⋀[R]^(i + j) M) := by
  rw [← (hfg.exteriorPowerGradedMap_injective hf hg i j).eq_iff,
    exteriorPowerGradedMap_exteriorPowerGradedComponent, eq_comm]

/-- The component of the extension filtration sends $`f a \land b` to $`a \otimes g b`. -/
@[simp]
theorem exteriorPowerGradedComponent_exteriorPowerWedge_tmul [Module.Projective R M'']
    (hfg : Function.Exact f g) (hf : Function.Injective f) (hg : Function.Surjective g) {i j : ℕ}
    (a : ⋀[R]^i M') (b : ⋀[R]^j M)
    (h : f.exteriorPowerWedge i j (a ⊗ₜ b) ∈
      (LinearMap.range f).exteriorPowerFiltration (i + j) i) :
    hfg.exteriorPowerGradedComponent hf hg i j ⟨f.exteriorPowerWedge i j (a ⊗ₜ b), h⟩ =
      a ⊗ₜ exteriorPower.map j g b :=
  (hfg.exteriorPowerGradedComponent_eq_iff hf hg).mpr (by simp)

/-- The component of the extension filtration maps $`F^i` onto
$`\bigwedge^i M' \otimes \bigwedge^j M''`. -/
theorem exteriorPowerGradedComponent_surjective [Module.Projective R M'']
    (hfg : Function.Exact f g) (hf : Function.Injective f) (hg : Function.Surjective g)
    (i j : ℕ) : Function.Surjective (hfg.exteriorPowerGradedComponent hf hg i j) := by
  rw [exteriorPowerGradedComponent, LinearMap.coe_comp, LinearEquiv.coe_toLinearMap]
  exact (LinearEquiv.surjective _).comp (LinearMap.submoduleMap_surjective _ _)

/-- The kernel of the component of the extension filtration on $`F^i` is $`F^{i+1}`, as a submodule
of $`F^i`. -/
theorem ker_exteriorPowerGradedComponent [Module.Projective R M''] (hfg : Function.Exact f g)
    (hf : Function.Injective f) (hg : Function.Surjective g) (i j : ℕ) :
    LinearMap.ker (hfg.exteriorPowerGradedComponent hf hg i j) =
      ((LinearMap.range f).exteriorPowerFiltration (i + j) (i + 1)).submoduleOf
        ((LinearMap.range f).exteriorPowerFiltration (i + j) i) := by
  rw [exteriorPowerGradedComponent, LinearEquiv.ker_comp, LinearMap.ker_submoduleMap, ker_mkQ]

/-- *Naturality of the graded pieces.* For a morphism $`(\alpha, \beta, \gamma)` of exact sequences
$`M' \to M \to M'' \to 0` and $`N' \to N \to N'' \to 0`, the map $`\bigwedge^{i+j} \beta` on the
quotients by $`F^{i+1}` intertwines the canonical maps of the graded pieces with
$`\bigwedge^i \alpha \otimes \bigwedge^j \gamma`. -/
theorem mapQ_comp_exteriorPowerGradedMap {N N' N'' : Type*} [AddCommGroup N] [Module R N]
    [AddCommGroup N'] [Module R N'] [AddCommGroup N''] [Module R N''] {f₂ : N' →ₗ[R] N}
    {g₂ : N →ₗ[R] N''} (hfg : Function.Exact f g) (hg : Function.Surjective g)
    (hfg₂ : Function.Exact f₂ g₂) (hg₂ : Function.Surjective g₂) {α : M' →ₗ[R] N'}
    {β : M →ₗ[R] N} {γ : M'' →ₗ[R] N''} (h₁ : β ∘ₗ f = f₂ ∘ₗ α) (h₂ : g₂ ∘ₗ β = γ ∘ₗ g)
    (i j : ℕ) :
    mapQ _ _ (exteriorPower.map (i + j) β) (map_le_iff_le_comap.mp
        (map_exteriorPowerFiltration_le (LinearMap.range f) β (N₂ := LinearMap.range f₂)
          (fun _ ⟨y, hy⟩ ↦ ⟨α y, hy ▸ (LinearMap.congr_fun h₁ y).symm⟩)
          _ _)) ∘ₗ
        hfg.exteriorPowerGradedMap hg i j =
      hfg₂.exteriorPowerGradedMap hg₂ i j ∘ₗ
        TensorProduct.map (exteriorPower.map i α) (exteriorPower.map j γ) := by
  refine (LinearMap.cancel_right (LinearMap.lTensor_surjective (⋀[R]^i M')
    (exteriorPower.map_surjective (n := j) hg))).mp (TensorProduct.ext' fun a b ↦ ?_)
  have hβ := LinearMap.congr_fun (LinearMap.map_comp_exteriorPowerWedge h₁ i j) (a ⊗ₜ b)
  have hγ : exteriorPower.map j γ (exteriorPower.map j g b) =
      exteriorPower.map j g₂ (exteriorPower.map j β b) := by
    simpa [exteriorPower.map_comp] using
      (LinearMap.congr_fun (congrArg (exteriorPower.map j) h₂) b).symm
  simp only [LinearMap.comp_apply, TensorProduct.map_tmul] at hβ
  simp [hβ, hγ]

end Function.Exact
