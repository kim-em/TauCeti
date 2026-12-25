/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.FiniteExtension
public import TauCeti.NumberTheory.LocalField.InertiaDegree
public import TauCeti.NumberTheory.LocalField.Unramified.Inertia.Basic
import TauCeti.GroupTheory.Index.Basic
import TauCeti.NumberTheory.LocalField.Teichmuller
import TauCeti.Topology.Algebra.Group.Subgroup
import scripts.DocRoles

set_option doc.verso true

/-!
# Inertia and Frobenius along a finite extension of local fields

Let $`L/K` be a finite extension of nonarchimedean local fields with residue degree $`f = f(L/K)`,
embedded in a separable closure of $`K` by $`\iota`, and let
{name}`TauCeti.absoluteGaloisGroupExtend` applied to $`K`, $`L` and $`\iota` (ι), a monoid
homomorphism from $`G_L` to $`G_K` be the resulting embedding of absolute Galois groups. If $`q` is
the cardinality of the residue field of $`K`, that of $`L` is $`q^f`, so the generators of the
maximal unramified extensions, the roots of the polynomials $`X^{q^g} - X` and $`X^{q^{fg}} - X`,
correspond under the identification of separable closures. Consequently an element $`\tau \in G_L`
acts on $`L^{ur}` as the $`n`-th power of the arithmetic Frobenius of $`L` exactly when its image
acts on $`K^{ur}` as the $`f n`-th power of the arithmetic Frobenius of $`K`. In particular:

* the inertia subgroup of $`L` is the preimage of that of $`K`;
* an arithmetic Frobenius lift of $`L` acts on $`K^{ur}` as the $`f`-th power of Frobenius;
* if the image of $`\tau` acts on $`K^{ur}` as an integral power $`m` of Frobenius, then
  $`f \mid m`: the element fixes $`L`, and hence its Teichmüller representatives, whose residues
  generate the degree-$`f` extension of the residue field of $`K`.

These are the inputs of the functoriality of the local Weil group under finite extensions.

They also determine how inertia sits along the extension. Since Frobenius generates
$`\operatorname{Gal}(K^{ur}/K)` topologically, the image of $`G_L` there is the open subgroup of
index $`f`, so $`G_L \cdot I_K` has index $`f` in $`G_K`. As $`G_L` has index $`[L : K] = e f` in
$`G_K`, the image $`I_L = G_L \cap I_K` of the inertia subgroup of $`L` has index $`e = e(L/K)` in
that of $`K`.

The description of inertia through the roots of $`X^{q^g} - X` needs no chosen embedding: under any
ring isomorphism $`L^{alg} \simeq K^{alg}`, elements of $`G_L` and $`G_K` that correspond lie in the
inertia subgroups together. This identifies the inertia subgroup of a finite extension $`M` of $`K`
inside $`K^{alg}` with the elements of $`I_K` fixing $`M`, once $`K^{alg}` is read as an algebraic
closure of $`M`.

## Main results

* {forward}`RingEquiv.mem_inertiaSubgroup_iff_of_semiconj`: if
  $`\varphi \circ \tau = \sigma \circ \varphi` for a ring isomorphism
  $`\varphi : L^{alg} \simeq K^{alg}`, then $`\sigma \in I_K` exactly when $`\tau \in I_L`.
* {forward}`TauCeti.restrictMaximalUnramifiedHom_absoluteGaloisGroupExtend_eq_zpow_iff`: the image
  of $`\tau \in G_L` acts on $`K^{ur}` as $`\operatorname{Frob}_K^{f n}` exactly when $`\tau` acts
  on $`L^{ur}` as $`\operatorname{Frob}_L^{n}`, for every integer $`n`.
* {forward}`TauCeti.absoluteGaloisGroupExtend_mem_inertiaSubgroup_iff`: $`I_L` is the preimage of
  $`I_K`.
* {forward}`TauCeti.IsArithFrobeniusLift.restrictMaximalUnramifiedHom_absoluteGaloisGroupExtend`,
  {forward}`TauCeti.IsArithFrobeniusLift.unramifiedZHatHom_absoluteGaloisGroupExtend`: an arithmetic
  Frobenius lift of $`L` acts on $`K^{ur}` as $`\operatorname{Frob}_K^{f}`, so its unramified
  projection to $`\hat{\mathbb{Z}}` is
  {forward_lean (ns := TauCeti.IsArithFrobeniusLift)}`zHat.gen ^ f`.
* {forward}`TauCeti.inertiaDegree_dvd_of_restrictMaximalUnramifiedHom_absoluteGaloisGroupExtend_eq_zpow`:
  an element of $`G_L` acting on $`K^{ur}` as $`\operatorname{Frob}_K^{m}` has $`f \mid m`.
* {forward}`TauCeti.comap_absoluteGaloisGroupExtend_inertiaSubgroup`,
  {forward}`TauCeti.map_absoluteGaloisGroupExtend_inertiaSubgroup`: $`I_L` is the preimage of
  $`I_K`, and its image is $`I_K \cap G_L`.
* {forward}`TauCeti.index_map_restrictMaximalUnramifiedHom_range_absoluteGaloisGroupExtend`,
  {forward}`TauCeti.index_range_absoluteGaloisGroupExtend_sup_inertiaSubgroup`: the image of $`G_L`
  in $`\operatorname{Gal}(K^{ur}/K)` has index $`f`, and so does $`G_L \cdot I_K` in $`G_K`.
* {forward}`TauCeti.relIndex_map_absoluteGaloisGroupExtend_inertiaSubgroup`: the image of $`I_L` has
  index $`e(L/K)` in $`I_K`; in particular it is $`I_K` when $`e(L/K) = 1`
  ({forward}`TauCeti.map_absoluteGaloisGroupExtend_inertiaSubgroup_of_ramificationIndex_eq_one`).

## References

* J.-P. Serre, _Local Fields_, Chapter III, §5.
* J. Neukirch, _Algebraic Number Theory_, Chapter II, §9.
-/

public section

noncomputable section

open ValuativeRel IntermediateField

namespace RingEquiv

open TauCeti

variable {K L : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L]

/-- *Inertia along an identification of algebraic closures.* Let $`L/K` be an extension of
nonarchimedean local fields and {lean}`φ : L^{alg} ≃ K^{alg}` a ring isomorphism, and let
$`\tau \in G_L` and $`\sigma \in G_K` correspond under {lean}`φ`, that is
$`\varphi \circ \tau = \sigma \circ \varphi`. Then {lean}`σ` lies in the inertia subgroup of
{lean}`K` exactly when {lean}`τ` lies in that of {lean}`L`. No compatibility of {lean}`φ` with
{lean}`L` or {lean}`K` is needed: both inertia subgroups are cut out by the roots of the polynomials
$`X^{q^g} - X`, which every ring isomorphism preserves. -/
theorem mem_inertiaSubgroup_iff_of_semiconj (φ : AlgebraicClosure L ≃+* AlgebraicClosure K)
    {τ : Gal(AlgebraicClosure L/L)} {σ : Gal(AlgebraicClosure K/K)} (h : Function.Semiconj φ τ σ) :
    σ ∈ inertiaSubgroup K ↔ τ ∈ inertiaSubgroup L := by
  refine ⟨fun hσ ↦ mem_inertiaSubgroup_iff_pow_natCard_pow_eq_self.2 fun z g hg hz ↦ ?_,
    fun hτ ↦ mem_inertiaSubgroup_iff_pow_natCard_pow_eq_self.2 fun x g hg hx ↦ ?_⟩
  · -- A root of `X^{(q^f)^g} − X` is a root of `X^{q^{f g}} − X`.
    rw [natCard_residueField K L, ← pow_mul] at hz
    refine φ.injective ((h z).trans ?_)
    exact mem_inertiaSubgroup_iff_pow_natCard_pow_eq_self.1 hσ (φ z) _
      (mul_ne_zero inertiaDegree_pos.ne' hg) (by rw [← map_pow, hz])
  · obtain ⟨z, rfl⟩ := φ.surjective x
    have hz : z ^ Nat.card 𝓀[K] ^ g = z := φ.injective (by rw [map_pow, hx])
    exact (h z).symm.trans (congrArg φ (mem_inertiaSubgroup_iff_pow_natCard_pow_eq_self.1 hτ z g
      hg (pow_natCard_residueField_pow_eq_self hz)))

end RingEquiv

namespace TauCeti

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-- The roots of the polynomials $`X^{q^g} - X`, $`g \ne 0`, are separable over {lean}`K`: they
generate the maximal unramified extension, which is Galois over {lean}`K`. -/
private theorem mem_separableClosure_of_pow_natCard_pow_eq_self {x : AlgebraicClosure K} {g : ℕ}
    (hg : g ≠ 0) (hx : x ^ Nat.card 𝓀[K] ^ g = x) :
    x ∈ separableClosure K (AlgebraicClosure K) :=
  le_separableClosure K _ (maximalUnramifiedExtension K (AlgebraicClosure K))
    ((maximalUnramifiedExtension_eq_adjoin K _).ge (subset_adjoin _ _ ⟨g, hg, hx⟩))

variable {L : Type*} [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L] [FiniteDimensional K L]
  (ι : L →ₐ[K] SeparableClosure K)

omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] [ValuativeRel L]
  [TopologicalSpace L] [IsNonarchimedeanLocalField L] [ValuativeExtension K L] in
/-- *Transport of the action on roots along {name}`absoluteGaloisGroupExtend`.* Let
$`M, N : \mathbb{N}` be such that the roots of $`X^M - X` are separable over both {lean}`K` and
{lean}`L`. Then the image of $`\tau \in G_L` raises every root of $`X^M - X` in $`K^{alg}` to the
{lean}`N`-th power exactly when {lean}`τ` raises every root of $`X^M - X` in $`L^{alg}` to the
{lean}`N`-th power, since the separable closures of {lean}`K` and {lean}`L` are identified
compatibly with the two Galois actions. -/
private theorem forall_absoluteGaloisGroupExtend_apply_iff (τ : Field.absoluteGaloisGroup L)
    {M N : ℕ}
    (hK : ∀ x : AlgebraicClosure K, x ^ M = x → x ∈ separableClosure K (AlgebraicClosure K))
    (hL : ∀ z : AlgebraicClosure L, z ^ M = z → z ∈ separableClosure L (AlgebraicClosure L)) :
    (∀ x : AlgebraicClosure K, x ^ M = x →
        DFunLike.coe (F := Gal(AlgebraicClosure K/K)) (absoluteGaloisGroupExtend K L ι τ) x =
          x ^ N) ↔
      ∀ z : AlgebraicClosure L, z ^ M = z →
        DFunLike.coe (F := Gal(AlgebraicClosure L/L)) τ z = z ^ N := by
  set e := separableClosureRingEquiv K L ι
  -- On `Lˢ`, the image of `τ` acts through `e` as `τ` does.
  have key (z : SeparableClosure L) :
      DFunLike.coe (F := Gal(AlgebraicClosure K/K)) (absoluteGaloisGroupExtend K L ι τ)
          (e z : AlgebraicClosure K) =
        (e (absoluteGaloisGroupRestrictEquiv L τ z) : AlgebraicClosure K) :=
    (coe_absoluteGaloisGroupRestrictEquiv_apply K _ (e z)).symm.trans
      (congrArg Subtype.val (absoluteGaloisGroupExtend_apply_separableClosureRingEquiv K L ι τ z))
  have hfix (z : SeparableClosure L) : (e z : AlgebraicClosure K) ^ M = e z ↔ z ^ M = z := by
    rw [← SubmonoidClass.coe_pow, ← map_pow, Subtype.coe_inj, e.injective.eq_iff]
  have hact (z : SeparableClosure L) :
      DFunLike.coe (F := Gal(AlgebraicClosure K/K)) (absoluteGaloisGroupExtend K L ι τ)
          (e z : AlgebraicClosure K) = (e z : AlgebraicClosure K) ^ N ↔
        DFunLike.coe (F := Gal(AlgebraicClosure L/L)) τ (z : AlgebraicClosure L) =
          (z : AlgebraicClosure L) ^ N := by
    rw [key, ← SubmonoidClass.coe_pow, ← map_pow, Subtype.coe_inj, e.injective.eq_iff,
      ← Subtype.coe_inj, coe_absoluteGaloisGroupRestrictEquiv_apply L τ z, SubmonoidClass.coe_pow]
  refine ⟨fun h z hz ↦ ?_, fun h x hx ↦ ?_⟩
  · set zs : SeparableClosure L := ⟨z, hL z hz⟩
    exact (hact zs).1 (h _ ((hfix zs).2 (Subtype.ext (by simpa [zs] using hz))))
  · set zs : SeparableClosure L := e.symm ⟨x, hK x hx⟩
    have hzs : (e zs : AlgebraicClosure K) = x := by simp [zs]
    have hzM : zs ^ M = zs := (hfix zs).1 (by rw [hzs, hx])
    rw [← hzs]
    exact (hact zs).2 (h _ (by rw [← SubmonoidClass.coe_pow, hzM]))

/-- Transport of the action on the generators of the maximal unramified extensions: the image of
$`\tau \in G_L` raises the roots of the polynomials $`X^{q^g} - X` over {lean}`K` to the
$`q^{f n}`-th power exactly when {lean}`τ` raises the roots of the polynomials $`X^{(q^f)^g} - X`
over {lean}`L` to the $`(q^f)^n`-th power. -/
private theorem forall_absoluteGaloisGroupExtend_apply_pow_iff (τ : Field.absoluteGaloisGroup L)
    (n : ℕ) :
    (∀ (x : AlgebraicClosure K) (g : ℕ), g ≠ 0 → x ^ Nat.card 𝓀[K] ^ g = x →
        DFunLike.coe (F := Gal(AlgebraicClosure K/K)) (absoluteGaloisGroupExtend K L ι τ) x =
          x ^ Nat.card 𝓀[K] ^ (inertiaDegree K L * n)) ↔
      ∀ (z : AlgebraicClosure L) (g : ℕ), g ≠ 0 → z ^ Nat.card 𝓀[L] ^ g = z →
        DFunLike.coe (F := Gal(AlgebraicClosure L/L)) τ z = z ^ Nat.card 𝓀[L] ^ n := by
  have hf : inertiaDegree K L ≠ 0 := inertiaDegree_pos.ne'
  have hexp : Nat.card 𝓀[K] ^ (inertiaDegree K L * n) = Nat.card 𝓀[L] ^ n := by
    rw [natCard_residueField K L, pow_mul]
  simp_rw [hexp]
  refine ⟨fun h z g hg hz ↦ ?_, fun h x g hg hx ↦ ?_⟩
  · -- The roots of `X^{(q^f)^g} − X` are those of `X^{q^{f g}} − X`.
    rw [natCard_residueField K L, ← pow_mul] at hz ⊢
    refine (forall_absoluteGaloisGroupExtend_apply_iff ι τ
      (fun x hx ↦ mem_separableClosure_of_pow_natCard_pow_eq_self (mul_ne_zero hf hg) hx)
      (fun z hz ↦ mem_separableClosure_of_pow_natCard_pow_eq_self hg
        (by rwa [natCard_residueField K L, ← pow_mul]))).1
      (fun x hx ↦ ?_) z hz
    rw [hexp]
    exact h x _ (mul_ne_zero hf hg) hx
  · exact (forall_absoluteGaloisGroupExtend_apply_iff ι τ
      (fun x hx ↦ mem_separableClosure_of_pow_natCard_pow_eq_self hg hx)
      (fun z hz ↦ mem_separableClosure_of_pow_natCard_pow_eq_self hg
        (pow_natCard_residueField_pow_eq_self hz))).2
      (fun z hz ↦ h z g hg (pow_natCard_residueField_pow_eq_self hz)) x hx

/-- *Frobenius along a finite extension.* For $`n : \mathbb{N}`, the image of $`\tau \in G_L` in
$`G_K` acts on $`K^{ur}` as the $`f n`-th power of the arithmetic Frobenius of {lean}`K`, where
$`f = f(L/K)`, exactly when {lean}`τ` acts on $`L^{ur}` as the {lean}`n`-th power of the arithmetic
Frobenius of {lean}`L`. -/
theorem restrictMaximalUnramifiedHom_absoluteGaloisGroupExtend_eq_pow_iff
    (τ : Field.absoluteGaloisGroup L) (n : ℕ) :
    restrictMaximalUnramifiedHom K (absoluteGaloisGroupExtend K L ι τ) =
        maximalUnramifiedFrobenius K (AlgebraicClosure K) ^ (inertiaDegree K L * n) ↔
      restrictMaximalUnramifiedHom L τ = maximalUnramifiedFrobenius L (AlgebraicClosure L) ^ n := by
  rw [restrictMaximalUnramifiedHom_eq_frobenius_pow_iff,
    restrictMaximalUnramifiedHom_eq_frobenius_pow_iff]
  exact forall_absoluteGaloisGroupExtend_apply_pow_iff ι τ n

/-- *Frobenius along a finite extension, integral powers.* For $`n : \mathbb{Z}`, the image of
$`\tau \in G_L` in $`G_K` acts on $`K^{ur}` as the $`f n`-th power of the arithmetic Frobenius of
{lean}`K`, where $`f = f(L/K)`, exactly when {lean}`τ` acts on $`L^{ur}` as the {lean}`n`-th power
of the arithmetic Frobenius of {lean}`L`. -/
theorem restrictMaximalUnramifiedHom_absoluteGaloisGroupExtend_eq_zpow_iff
    (τ : Field.absoluteGaloisGroup L) (n : ℤ) :
    restrictMaximalUnramifiedHom K (absoluteGaloisGroupExtend K L ι τ) =
        maximalUnramifiedFrobenius K (AlgebraicClosure K) ^ ((inertiaDegree K L : ℤ) * n) ↔
      restrictMaximalUnramifiedHom L τ = maximalUnramifiedFrobenius L (AlgebraicClosure L) ^ n := by
  obtain ⟨n, rfl | rfl⟩ := n.eq_nat_or_neg
  · exact_mod_cast restrictMaximalUnramifiedHom_absoluteGaloisGroupExtend_eq_pow_iff ι τ n
  · -- Apply the natural-number case to `τ⁻¹`.
    have h := restrictMaximalUnramifiedHom_absoluteGaloisGroupExtend_eq_pow_iff ι τ⁻¹ n
    rw [map_inv, map_inv, map_inv, inv_eq_iff_eq_inv, inv_eq_iff_eq_inv] at h
    rw [mul_neg, zpow_neg, zpow_neg, ← Nat.cast_mul, zpow_natCast, zpow_natCast]
    exact h

/-- *Inertia along a finite extension.* An element of $`G_L` lies in the inertia subgroup of
{lean}`L` exactly when its image in $`G_K` lies in the inertia subgroup of {lean}`K`: $`I_L` is the
preimage of $`I_K`. -/
theorem absoluteGaloisGroupExtend_mem_inertiaSubgroup_iff {τ : Field.absoluteGaloisGroup L} :
    absoluteGaloisGroupExtend K L ι τ ∈ inertiaSubgroup K ↔ τ ∈ inertiaSubgroup L := by
  simpa [← ker_restrictMaximalUnramifiedHom] using
    restrictMaximalUnramifiedHom_absoluteGaloisGroupExtend_eq_pow_iff ι τ 0

/-- *Frobenius lifts along a finite extension.* An arithmetic Frobenius lift of {lean}`L` acts on
$`K^{ur}` as the $`f`-th power of the arithmetic Frobenius of {lean}`K`, where $`f = f(L/K)`. -/
theorem IsArithFrobeniusLift.restrictMaximalUnramifiedHom_absoluteGaloisGroupExtend
    {τ : Field.absoluteGaloisGroup L} (hτ : IsArithFrobeniusLift L τ) :
    restrictMaximalUnramifiedHom K (absoluteGaloisGroupExtend K L ι τ) =
      maximalUnramifiedFrobenius K (AlgebraicClosure K) ^ inertiaDegree K L := by
  simpa using (restrictMaximalUnramifiedHom_absoluteGaloisGroupExtend_eq_pow_iff ι τ 1).2
    (by simpa using hτ)

/-- The unramified projection $`G_K \to \hat{\mathbb{Z}}` sends the image of an arithmetic Frobenius
lift of {lean}`L` to {forward_lean}`zHat.gen ^ f`, where $`f = f(L/K)`. -/
theorem IsArithFrobeniusLift.unramifiedZHatHom_absoluteGaloisGroupExtend
    {τ : Field.absoluteGaloisGroup L} (hτ : IsArithFrobeniusLift L τ) :
    unramifiedZHatHom K (absoluteGaloisGroupExtend K L ι τ) = zHat.gen ^ inertiaDegree K L := by
  rw [unramifiedZHatHom_apply, hτ.restrictMaximalUnramifiedHom_absoluteGaloisGroupExtend ι, map_pow,
    maximalUnramifiedGaloisGroupEquivZHat_apply_frobenius]

/-- If the image of $`\tau \in G_L` acts on $`K^{ur}` as the {lean}`m`-th power of Frobenius, for
$`m : \mathbb{N}`, then {lean}`τ` raises every element of the residue field of {lean}`L` to the
$`q^m`-th power: it fixes the Teichmüller representatives, which are roots of $`X^{q^f} - X`. -/
private theorem pow_natCard_pow_eq_self_of_restrictMaximalUnramifiedHom_eq_pow
    {τ : Field.absoluteGaloisGroup L} {m : ℕ}
    (h : restrictMaximalUnramifiedHom K (absoluteGaloisGroupExtend K L ι τ) =
      maximalUnramifiedFrobenius K (AlgebraicClosure K) ^ m) (a : 𝓀[L]) :
    a ^ Nat.card 𝓀[K] ^ m = a := by
  have hf : inertiaDegree K L ≠ 0 := inertiaDegree_pos.ne'
  -- `τ` raises the roots of `X^{q^f} − X` in `L^{alg}` to the `q^m`-th power.
  have hτ := (forall_absoluteGaloisGroupExtend_apply_iff ι τ
    (M := Nat.card 𝓀[K] ^ inertiaDegree K L)
    (fun x hx ↦ mem_separableClosure_of_pow_natCard_pow_eq_self hf hx)
    (fun z hz ↦ mem_separableClosure_of_pow_natCard_pow_eq_self one_ne_zero
      (by rwa [pow_one, natCard_residueField K L]))).1
    (fun x hx ↦ restrictMaximalUnramifiedHom_eq_frobenius_pow_iff.1 h x _ hf hx)
  -- The Teichmüller representative `ω` of `a` is such a root, and `τ` fixes it.
  set ω : L := ((teichmullerLift L a : 𝒪[L]) : L)
  have hω : ω ^ Nat.card 𝓀[K] ^ inertiaDegree K L = ω := by
    rw [← natCard_residueField K L]
    exact congrArg Subtype.val (teichmullerLift_pow_natCard L a)
  have h' := hτ (algebraMap L (AlgebraicClosure L) ω) (by rw [← map_pow, hω])
  have hc : DFunLike.coe (F := Gal(AlgebraicClosure L/L)) τ (algebraMap L (AlgebraicClosure L) ω) =
      algebraMap L (AlgebraicClosure L) ω :=
    AlgEquiv.commutes τ ω
  rw [hc, ← map_pow] at h'
  have hω' : teichmullerLift L a ^ Nat.card 𝓀[K] ^ m = teichmullerLift L a :=
    Subtype.ext ((FaithfulSMul.algebraMap_injective L _ h').symm.trans (by simp [ω]))
  simpa using congrArg (IsLocalRing.residue 𝒪[L]) hω'

/-- The natural-number case of
{forward}`inertiaDegree_dvd_of_restrictMaximalUnramifiedHom_absoluteGaloisGroupExtend_eq_zpow`. -/
private theorem inertiaDegree_dvd_of_restrictMaximalUnramifiedHom_absoluteGaloisGroupExtend_eq_pow
    {τ : Field.absoluteGaloisGroup L} {m : ℕ}
    (h : restrictMaximalUnramifiedHom K (absoluteGaloisGroupExtend K L ι τ) =
      maximalUnramifiedFrobenius K (AlgebraicClosure K) ^ m) :
    inertiaDegree K L ∣ m := by
  let _ := Fintype.ofFinite 𝓀[K]
  let _ := Fintype.ofFinite 𝓀[L]
  -- The `m`-th power of the Frobenius of `𝓀[L] / 𝓀[K]` is trivial, and its order is `f`.
  rw [inertiaDegree_def, ← FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic 𝓀[K] 𝓀[L]]
  refine orderOf_dvd_of_pow_eq_one (AlgEquiv.ext fun a ↦ ?_)
  rw [AlgEquiv.coe_pow, FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate, AlgEquiv.one_apply,
    ← Nat.card_eq_fintype_card]
  exact pow_natCard_pow_eq_self_of_restrictMaximalUnramifiedHom_eq_pow ι h a

/-- *Divisibility by the residue degree.* If the image of $`\tau \in G_L` in $`G_K` acts on
$`K^{ur}` as the {lean}`m`-th power of the arithmetic Frobenius of {lean}`K`, then the residue
degree $`f(L/K)` divides {lean}`m`: the $`q^m`-th power map fixes the residue field of {lean}`L`, of
degree $`f(L/K)` over that of {lean}`K`. -/
theorem inertiaDegree_dvd_of_restrictMaximalUnramifiedHom_absoluteGaloisGroupExtend_eq_zpow
    {τ : Field.absoluteGaloisGroup L} {m : ℤ}
    (h : restrictMaximalUnramifiedHom K (absoluteGaloisGroupExtend K L ι τ) =
      maximalUnramifiedFrobenius K (AlgebraicClosure K) ^ m) :
    (inertiaDegree K L : ℤ) ∣ m := by
  obtain ⟨k, rfl | rfl⟩ := m.eq_nat_or_neg
  · exact Int.natCast_dvd_natCast.2
      (inertiaDegree_dvd_of_restrictMaximalUnramifiedHom_absoluteGaloisGroupExtend_eq_pow ι
        (by exact_mod_cast h))
  · -- Apply the natural-number case to `τ⁻¹`.
    refine Int.dvd_neg.2 (Int.natCast_dvd_natCast.2
      (inertiaDegree_dvd_of_restrictMaximalUnramifiedHom_absoluteGaloisGroupExtend_eq_pow ι
        (τ := τ⁻¹) ?_))
    rw [map_inv, map_inv, h, zpow_neg, inv_inv, zpow_natCast]

/-! ### Inertia and its index along a finite extension -/

/-- *Inertia along a finite extension, as a preimage.* The inertia subgroup of {lean}`L` is the
preimage of that of {lean}`K` under the embedding $`G_L \to G_K`. -/
@[simp]
theorem comap_absoluteGaloisGroupExtend_inertiaSubgroup :
    (inertiaSubgroup K).comap (absoluteGaloisGroupExtend K L ι) = inertiaSubgroup L :=
  Subgroup.ext fun _ ↦ absoluteGaloisGroupExtend_mem_inertiaSubgroup_iff ι

/-- *Inertia along a finite extension, as an image.* The image of the inertia subgroup of {lean}`L`
in $`G_K` is the part of the inertia subgroup of {lean}`K` lying in the image of $`G_L`. -/
@[simp]
theorem map_absoluteGaloisGroupExtend_inertiaSubgroup :
    (inertiaSubgroup L).map (absoluteGaloisGroupExtend K L ι) =
      inertiaSubgroup K ⊓ (absoluteGaloisGroupExtend K L ι).range := by
  rw [← comap_absoluteGaloisGroupExtend_inertiaSubgroup ι, Subgroup.map_comap_eq, inf_comm]

/-- The integers {lean}`m` such that $`\operatorname{Frob}_K^{m}` is the action on $`K^{ur}` of an
element of $`G_L` are the multiples of the residue degree $`f(L/K)`. -/
private theorem zpow_mem_map_restrictMaximalUnramifiedHom_range_iff (m : ℤ) :
    maximalUnramifiedFrobenius K (AlgebraicClosure K) ^ m ∈
        (absoluteGaloisGroupExtend K L ι).range.map (restrictMaximalUnramifiedHom K) ↔
      (inertiaDegree K L : ℤ) ∣ m := by
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨τ, rfl⟩, h⟩
    exact inertiaDegree_dvd_of_restrictMaximalUnramifiedHom_absoluteGaloisGroupExtend_eq_zpow ι h
  · -- The `k`-th power of an arithmetic Frobenius lift of `L` acts as `Frob_K ^ (f k)`.
    rintro ⟨k, rfl⟩
    obtain ⟨σ, hσ⟩ := exists_isArithFrobeniusLift L
    refine ⟨_, ⟨σ ^ k, rfl⟩, ?_⟩
    rw [map_zpow, map_zpow, hσ.restrictMaximalUnramifiedHom_absoluteGaloisGroupExtend ι,
      ← zpow_natCast, ← zpow_mul]

/-- *The image of $`G_L` in $`\operatorname{Gal}(K^{ur}/K)` has index $`f(L/K)`*: the elements of
$`G_L` act on $`K^{ur}` through an open subgroup of index the residue degree. -/
theorem index_map_restrictMaximalUnramifiedHom_range_absoluteGaloisGroupExtend :
    ((absoluteGaloisGroupExtend K L ι).range.map (restrictMaximalUnramifiedHom K)).index =
      inertiaDegree K L := by
  -- The image `U` is open, so its index is that of its trace on the dense subgroup generated by
  -- Frobenius, and the powers of Frobenius in `U` are those with exponent divisible by `f(L/K)`.
  set H := (absoluteGaloisGroupExtend K L ι).range
  set U := H.map (restrictMaximalUnramifiedHom K)
  have hH : IsOpen (H : Set (Field.absoluteGaloisGroup K)) :=
    isOpen_range_absoluteGaloisGroupExtend K L ι
  have : U.FiniteIndex := ⟨ne_zero_of_dvd_ne_zero
    (by rw [index_range_absoluteGaloisGroupExtend]; exact Module.finrank_pos.ne')
    (H.index_map_dvd (restrictMaximalUnramifiedHom_surjective K))⟩
  -- `U` is the image of the compact subgroup `H`, so closed, and of finite index, so open.
  have : T2Space Gal(maximalUnramifiedExtension K (AlgebraicClosure K)/K) := krullTopology_t2
  have hU : IsOpen (U : Set (Gal(maximalUnramifiedExtension K (AlgebraicClosure K)/K))) :=
    U.isOpen_of_isClosed_of_finiteIndex (Subgroup.isClosed_map
      (H.isClosed_of_isOpen hH).isCompact _ (continuous_restrictMaximalUnramifiedHom K))
  have hdense : DenseRange (zpowersHom _ (maximalUnramifiedFrobenius K (AlgebraicClosure K))) := by
    rw [DenseRange, ← MonoidHom.coe_range, Subgroup.range_zpowersHom,
      Subgroup.dense_iff_topologicalClosure_eq_top]
    exact topologicalClosure_zpowers_maximalUnramifiedFrobenius
  have hcomap : U.comap (zpowersHom _ (maximalUnramifiedFrobenius K (AlgebraicClosure K))) =
      AddSubgroup.toSubgroup (AddSubgroup.zmultiples (inertiaDegree K L : ℤ)) := by
    ext m
    rw [Subgroup.mem_comap, zpowersHom_apply, zpow_mem_map_restrictMaximalUnramifiedHom_range_iff,
      Multiplicative.mem_toSubgroup, Int.mem_zmultiples_iff]
  rw [← Subgroup.index_comap_of_denseRange hdense hU, hcomap, AddSubgroup.index_toSubgroup,
    Int.index_zmultiples, Int.natAbs_natCast]

/-- *$`G_L \cdot I_K` has index $`f(L/K)` in $`G_K`.* -/
theorem index_range_absoluteGaloisGroupExtend_sup_inertiaSubgroup :
    ((absoluteGaloisGroupExtend K L ι).range ⊔ inertiaSubgroup K).index = inertiaDegree K L := by
  rw [← ker_restrictMaximalUnramifiedHom, ← Subgroup.comap_map_eq,
    Subgroup.index_comap_of_surjective _ (restrictMaximalUnramifiedHom_surjective K),
    index_map_restrictMaximalUnramifiedHom_range_absoluteGaloisGroupExtend]

/-- *The inertia subgroup of {lean}`L` has index $`e(L/K)` in that of {lean}`K`*: the image of
$`I_L` in $`G_K` is a subgroup of $`I_K` of index the ramification index of $`L/K`. -/
theorem relIndex_map_absoluteGaloisGroupExtend_inertiaSubgroup :
    ((inertiaSubgroup L).map (absoluteGaloisGroupExtend K L ι)).relIndex (inertiaSubgroup K) =
      ramificationIndex K L := by
  -- The image of `I_L` is `I_K ∩ G_L`, whose index in `I_K` is that of `G_L` in `G_L · I_K`, that
  -- is `[L : K] / f(L/K) = e(L/K)`.
  have h := Subgroup.relIndex_mul_index
    (le_sup_left : (absoluteGaloisGroupExtend K L ι).range ≤ _ ⊔ inertiaSubgroup K)
  rw [index_range_absoluteGaloisGroupExtend_sup_inertiaSubgroup,
    index_range_absoluteGaloisGroupExtend, ← ramificationIndex_mul_inertiaDegree,
    Subgroup.relIndex_sup_of_le_normalizer Subgroup.le_normalizer_of_normal] at h
  rw [map_absoluteGaloisGroupExtend_inertiaSubgroup, Subgroup.inf_relIndex_left]
  exact Nat.eq_of_mul_eq_mul_right inertiaDegree_pos h

/-- *Inertia along an unramified extension.* If $`e(L/K) = 1`, the image of the inertia subgroup
of {lean}`L` in $`G_K` is the inertia subgroup of {lean}`K`: $`I_L = I_K`. -/
theorem map_absoluteGaloisGroupExtend_inertiaSubgroup_of_ramificationIndex_eq_one
    (he : ramificationIndex K L = 1) :
    (inertiaSubgroup L).map (absoluteGaloisGroupExtend K L ι) = inertiaSubgroup K := by
  refine le_antisymm ?_ (Subgroup.relIndex_eq_one.mp
    ((relIndex_map_absoluteGaloisGroupExtend_inertiaSubgroup ι).trans he))
  rw [map_absoluteGaloisGroupExtend_inertiaSubgroup]
  exact inf_le_left

end TauCeti
