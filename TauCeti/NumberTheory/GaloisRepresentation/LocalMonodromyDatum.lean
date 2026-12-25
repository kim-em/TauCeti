/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.PadicNumbers
public import Mathlib.Topology.Algebra.OpenSubgroup
public import TauCeti.GroupTheory.GroupAction.ConjAct
public import TauCeti.Topology.Algebra.Group.Profinite.ZHat.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Local monodromy data

Let $`k` be a nonarchimedean local field with residue field $`\mathbb{F}_q`, and $`\mathcal{l}` a
prime different from the residue characteristic. Grothendieck's monodromy theorem and the
weight–monodromy conjecture only use four pieces of structure on the absolute Galois group $`G_k`:
the inertia subgroup $`I_k`, the $`\mathcal{l}`-adic tame character
$`t_{\mathcal{l}} : I_k \to \mathbb{Q}_{\mathcal{l}}`, the coset of geometric Frobenius lifts, and
the integer {forward (full := TauCeti.LocalMonodromyDatum.q)}`q`, linked by the twist
$`t_{\mathcal{l}}(\Phi \sigma \Phi^{-1}) = q^{-1} t_{\mathcal{l}}(\sigma)` for a geometric Frobenius
$`\Phi`. Following Scholze, this file axiomatizes that structure on an arbitrary profinite group, so
that purity can be defined relative to it and transported between groups that are not Galois groups
of discretely valued fields (such as the Galois group of a perfectoid field).

A *local monodromy datum* $`D` on a profinite group $`H` consists of

* a closed normal subgroup $`I`, the _inertia_;
* a continuous homomorphism $`t : I \to \mathbb{Q}_{\mathcal{l}}`, the _tame character_, which is
  not identically zero;
* an integer $`q \ge 2` prime to $`\mathcal{l}`;
* a coset $`\mathrm{Fr} = \Phi I` of $`I`, the _Frobenius coset_,

such that $`H / I \cong \hat{\mathbb{Z}}` as topological groups by an isomorphism sending
$`\mathrm{Fr}` to the generator, and $`t(\Phi \sigma \Phi^{-1}) = q^{-1} t(\sigma)` for
$`\Phi \in \mathrm{Fr}` and $`\sigma \in I`. The tame character is written multiplicatively, as a
continuous homomorphism to {name}`Multiplicative` applied to $`\mathbb{Q}_{\mathcal{l}}`, in the
same way as
{name (scope := "TauCeti.NumberTheory.LocalField.Tame.PadicCharacter")}`TauCeti.inertiaPadicTameCharacter`.
The latter takes values in $`\mathbb{Z}_{\mathcal{l}}(1)` rather than $`\mathbb{Q}_{\mathcal{l}}`,
so the tame character of a Galois group depends on a trivialization
$`\mathbb{Z}_{\mathcal{l}}(1) \cong \mathbb{Z}_{\mathcal{l}}`, which is determined only up to a
unit.

Data are _marked_: an isomorphism $`D \to D'` of local monodromy data is a topological group
isomorphism carrying inertia onto inertia and the Frobenius coset onto the Frobenius coset, with the
same {forward (full := TauCeti.LocalMonodromyDatum.q)}`q`, and with $`t' \circ \alpha = c t` for a
single constant $`c \in \mathbb{Q}_{\mathcal{l}}^x`. Rescaling the tame character by $`c` gives the
datum $`c \cdot D`, isomorphic to $`D` through the identity with constant $`c`.

## Main definitions

* {forward}`TauCeti.LocalMonodromyDatum` ℓ H: local monodromy data on the profinite group $`H`.
* {forward}`TauCeti.LocalMonodromyDatum.frobenius`: the Frobenius coset, as a subset of $`H`.
* The action of $`\mathbb{Q}_{\mathcal{l}}^\times` on {forward}`TauCeti.LocalMonodromyDatum` ℓ H by
  rescaling the tame character.
* {forward}`TauCeti.LocalMonodromyDatum.IsIso` D D' α c: $`\alpha` is an isomorphism of local
  monodromy data $`D \to D'` with constant $`c`.

## Main results

* {forward}`TauCeti.LocalMonodromyDatum.mem_frobenius_iff_inv_mul_mem`: the Frobenius coset is a
  single coset of inertia.
* {forward}`TauCeti.LocalMonodromyDatum.tame_conj_of_coe_eq_frobClass_pow`: conjugation by an
  element of the class $`\operatorname{frobClass}^n` divides the tame character by $`q^n`.
* {forward}`TauCeti.LocalMonodromyDatum.one_notMem_frobenius`: the Frobenius coset is not inertia
  itself.
* {forward}`TauCeti.LocalMonodromyDatum.denseRange_zpow_frobClass`: the class of Frobenius
  topologically generates $`H / I`.
* {forward}`TauCeti.LocalMonodromyDatum.exists_tame_ne_one_of_isOpen`: the tame character is not
  identically zero on any open subgroup of inertia.
* {forward}`TauCeti.LocalMonodromyDatum.IsIso.refl`,
  {forward (full := TauCeti.LocalMonodromyDatum.IsIso.symm)}`IsIso.symm`,
  {forward (full := TauCeti.LocalMonodromyDatum.IsIso.trans)}`IsIso.trans`: identity, inverse and
  composition of isomorphisms, with constants $`1`, $`c^{-1}` and $`c' \cdot c`.
* {forward}`TauCeti.LocalMonodromyDatum.isIso_refl_smul`,
  {forward (full := TauCeti.LocalMonodromyDatum.isIso_smul_refl)}`isIso_smul_refl`: the identity is
  an isomorphism $`D \to c \cdot D` with constant $`c`, and $`c \cdot D \to D` with constant
  $`c^{-1}`.
* {forward}`TauCeti.LocalMonodromyDatum.IsIso.smul_right`,
  {forward (full := TauCeti.LocalMonodromyDatum.IsIso.smul_left)}`IsIso.smul_left`: rescaling the
  target or the source of an isomorphism with constant $`c` by $`c'` changes the constant to
  $`c' \cdot c` or $`c \cdot c'^{-1}`.
* {forward}`TauCeti.LocalMonodromyDatum.IsIso.const_eq`,
  {forward (full := TauCeti.LocalMonodromyDatum.isIso_refl_smul_iff)}`isIso_refl_smul_iff`: the
  constant of an isomorphism is determined by the underlying group isomorphism.

## References

* P. Scholze, _Perfectoid spaces_, Publ. Math. IHÉS 116 (2012), §9: Proposition 9.1,
  Definition/Proposition 9.2 and the proof of Theorem 9.6.
-/

public section

noncomputable section

namespace TauCeti

universe u v w

/-- *A local monodromy datum* on a profinite group {lean}`H`, for a prime {lean}`ℓ`: a closed normal
subgroup {forward (full := TauCeti.LocalMonodromyDatum.inertia)}`inertia`, a continuous tame
character $`\operatorname{tame} : \operatorname{inertia} \to \mathbb{Q}_{\mathcal{l}}` (written
multiplicatively) that is not identically zero, an integer $`q \ge 2` prime to {lean}`ℓ`, and a
class {forward (full := TauCeti.LocalMonodromyDatum.frobClass)}`frobClass` in
$`H / \operatorname{inertia}`, whose elements form the Frobenius coset. The quotient
$`H / \operatorname{inertia}` is required to be isomorphic to $`\hat{\mathbb{Z}}` as a topological
group by an isomorphism sending {forward (full := TauCeti.LocalMonodromyDatum.frobClass)}`frobClass`
to the generator, and conjugation by a Frobenius element $`\Phi` scales the tame character by
$`q^{-1}`: $`t(\Phi \sigma \Phi^{-1}) = q^{-1} t(\sigma)`. For a nonarchimedean local field $`k`
with residue field $`\mathbb{F}_q` and $`\mathcal{l} \ne p`, the absolute Galois group carries such
a datum with inertia $`I_k`, the coset of geometric Frobenius lifts, and as tame character the
{lean}`ℓ`-adic tame character
{name (scope := "TauCeti.NumberTheory.LocalField.Tame.PadicCharacter")}`TauCeti.inertiaPadicTameCharacter`,
valued in $`\mathbb{Z}_{\mathcal{l}}(1)`, composed with a choice of trivialization
$`\mathbb{Z}_{\mathcal{l}}(1) \cong \mathbb{Z}_{\mathcal{l}}`. That choice is determined only up to
a unit of $`\mathbb{Z}_{\mathcal{l}}`, which is why isomorphisms of local monodromy data carry a
constant.

Since the tame character is invariant under conjugation by inertia, the twist holds on the whole
Frobenius coset as soon as it holds at one Frobenius lift
({name}`MonoidHom.map_conjNormal_eq_of_inv_mul_mem`).
-/
structure LocalMonodromyDatum (ℓ : ℕ) [Fact ℓ.Prime] (H : Type u) [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [CompactSpace H] [T2Space H] [TotallyDisconnectedSpace H] where
  /-- The inertia subgroup. -/
  inertia : Subgroup H
  isClosed_inertia : IsClosed (inertia : Set H)
  [normal_inertia : inertia.Normal]
  /-- The tame character $`\operatorname{inertia} \to \mathbb{Q}_{\mathcal{l}}`, written
  multiplicatively. -/
  tame : inertia →ₜ* Multiplicative ℚ_[ℓ]
  tame_ne_one : tame ≠ 1
  /-- The integer {forward (full := TauCeti.LocalMonodromyDatum.q)}`q`, by which conjugation by
  Frobenius divides the tame character. -/
  q : ℕ
  two_le_q : 2 ≤ q
  coprime_q : q.Coprime ℓ
  /-- The class of the Frobenius elements in $`H / \operatorname{inertia}`. -/
  frobClass : H ⧸ inertia
  exists_continuousMulEquiv_zHat : ∃ e : H ⧸ inertia ≃ₜ* zHat.{u}, e frobClass = zHat.gen
  tame_conj : ∀ Φ : H, (Φ : H ⧸ inertia) = frobClass → ∀ σ : inertia,
    (tame (MulAut.conjNormal Φ σ)).toAdd = (q : ℚ_[ℓ])⁻¹ * (tame σ).toAdd

namespace LocalMonodromyDatum

attribute [instance] normal_inertia

variable {ℓ : ℕ} [Fact ℓ.Prime]
  {H : Type u} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H] [T2Space H]
  [TotallyDisconnectedSpace H]
  {H' : Type v} [Group H'] [TopologicalSpace H'] [IsTopologicalGroup H'] [CompactSpace H']
  [T2Space H'] [TotallyDisconnectedSpace H']
  {H'' : Type w} [Group H''] [TopologicalSpace H''] [IsTopologicalGroup H''] [CompactSpace H'']
  [T2Space H''] [TotallyDisconnectedSpace H'']

section Basic

variable (D : LocalMonodromyDatum ℓ H)

/-- Inertia is compact: Mathlib's instance for closed subgroups of a compact group. -/
instance compactSpace_inertia : CompactSpace D.inertia :=
  inferInstanceAs (CompactSpace (⟨D.inertia, D.isClosed_inertia⟩ : ClosedSubgroup H))

/-- Inertia is closed, as an instance: with it, {lean}`H ⧸ D.inertia` is again a profinite group. -/
instance : IsClosed (D.inertia : Set H) :=
  D.isClosed_inertia

/-- The *Frobenius coset* of a local monodromy datum: the elements of {lean}`H` whose class modulo
inertia is {name}`frobClass`. -/
def frobenius : Set H :=
  {Φ | (Φ : H ⧸ D.inertia) = D.frobClass}

variable {D}

/-- Membership in the Frobenius coset. -/
@[simp]
theorem mem_frobenius {Φ : H} : Φ ∈ D.frobenius ↔ (Φ : H ⧸ D.inertia) = D.frobClass :=
  Iff.rfl

variable (D) in
/-- The Frobenius coset is nonempty. -/
theorem frobenius_nonempty : D.frobenius.Nonempty :=
  ⟨D.frobClass.out, QuotientGroup.out_eq' _⟩

/-- Two Frobenius elements differ by an element of inertia. -/
theorem inv_mul_mem_inertia {Φ Φ' : H} (hΦ : Φ ∈ D.frobenius) (hΦ' : Φ' ∈ D.frobenius) :
    Φ⁻¹ * Φ' ∈ D.inertia :=
  QuotientGroup.eq.1 (hΦ.trans hΦ'.symm)

/-- The Frobenius coset is the left coset of inertia through any of its elements. -/
theorem mem_frobenius_iff_inv_mul_mem {Φ Φ' : H} (hΦ : Φ ∈ D.frobenius) :
    Φ' ∈ D.frobenius ↔ Φ⁻¹ * Φ' ∈ D.inertia := by
  rw [mem_frobenius, ← hΦ, eq_comm, QuotientGroup.eq]

/-- A Frobenius element times an element of inertia is a Frobenius element. -/
theorem mul_mem_frobenius_right {Φ σ : H} (hΦ : Φ ∈ D.frobenius) (hσ : σ ∈ D.inertia) :
    Φ * σ ∈ D.frobenius := by
  rwa [mem_frobenius_iff_inv_mul_mem hΦ, inv_mul_cancel_left]

/-- An element of inertia times a Frobenius element is a Frobenius element. -/
theorem mul_mem_frobenius_left {σ Φ : H} (hσ : σ ∈ D.inertia) (hΦ : Φ ∈ D.frobenius) :
    σ * Φ ∈ D.frobenius := by
  rw [mem_frobenius, QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff σ).2 hσ, one_mul]
  exact hΦ

/-- An element lies in the class $`\operatorname{frobClass}^n` exactly when it differs from the
{lean}`n`-th power of a Frobenius element by an element of inertia. -/
theorem coe_eq_frobClass_pow_iff {Φ : H} (hΦ : Φ ∈ D.frobenius) (x : H) (n : ℕ) :
    (x : H ⧸ D.inertia) = D.frobClass ^ n ↔ (Φ ^ n)⁻¹ * x ∈ D.inertia := by
  rw [← mem_frobenius.1 hΦ, ← QuotientGroup.mk_pow, eq_comm, QuotientGroup.eq]

/-- The integer {name}`q` is a unit in $`\mathbb{Q}_{\mathcal{l}}`. -/
theorem q_ne_zero : (D.q : ℚ_[ℓ]) ≠ 0 :=
  Nat.cast_ne_zero.2 (by have := D.two_le_q; lia)

/-- The integer {name}`q` is different from $`1` in $`\mathbb{Q}_{\mathcal{l}}`. -/
theorem q_ne_one : (D.q : ℚ_[ℓ]) ≠ 1 :=
  Nat.cast_ne_one.2 (by have := D.two_le_q; lia)

/-- The integer {name}`q` is nonzero in every nontrivial algebra over $`\mathbb{Q}_{\mathcal{l}}`.
-/
theorem natCast_q_ne_zero {E : Type*} [Semiring E] [Nontrivial E] [Algebra ℚ_[ℓ] E] :
    (D.q : E) ≠ 0 := by
  rw [← map_natCast (algebraMap ℚ_[ℓ] E)]
  exact (map_ne_zero _).2 D.q_ne_zero

variable (D) in
/-- The tame character takes a nonzero value, in additive form. -/
theorem exists_toAdd_tame_ne_zero : ∃ σ, (D.tame σ).toAdd ≠ 0 := by
  obtain ⟨σ, hσ⟩ := DFunLike.ne_iff.1 D.tame_ne_one
  exact ⟨σ, fun h ↦ hσ (Multiplicative.toAdd.injective h)⟩

/-- The tame character is not identically zero on any open subgroup of inertia. -/
theorem exists_tame_ne_one_of_isOpen (U : Subgroup D.inertia) (hU : IsOpen (U : Set D.inertia)) :
    ∃ σ ∈ U, D.tame σ ≠ 1 := by
  -- `U` has finite index in the compact group `I`, so it contains a positive power `σ ^ n` of an
  -- element with `t(σ) ≠ 0`, and `t(σ ^ n) = n t(σ) ≠ 0` in characteristic zero.
  obtain ⟨σ, hσ⟩ := D.exists_toAdd_tame_ne_zero
  have : Finite (D.inertia ⧸ U) := U.quotient_finite_of_isOpen hU
  obtain ⟨n, hn, -, hσn⟩ := Subgroup.exists_pow_mem_of_index_ne_zero U.index_ne_zero_of_finite σ
  refine ⟨σ ^ n, hσn, fun h ↦ hσ ?_⟩
  replace h := congrArg Multiplicative.toAdd h
  rw [map_pow, toAdd_pow, toAdd_one, nsmul_eq_mul] at h
  exact (mul_eq_zero.1 h).resolve_left (Nat.cast_ne_zero.2 hn.ne')

/-- The tame character, viewed in a nontrivial algebra {lean}`E` over $`\mathbb{Q}_{\mathcal{l}}`,
is not identically zero on any open subgroup of inertia. -/
theorem exists_algebraMap_tame_ne_zero_of_isOpen {E : Type*} [Semiring E] [Nontrivial E]
    [Algebra ℚ_[ℓ] E] (U : Subgroup D.inertia) (hU : IsOpen (U : Set D.inertia)) :
    ∃ σ ∈ U, algebraMap ℚ_[ℓ] E (D.tame σ).toAdd ≠ 0 := by
  obtain ⟨σ, hσ, hσt⟩ := D.exists_tame_ne_one_of_isOpen U hU
  exact ⟨σ, hσ, (map_ne_zero _).2 fun h0 ↦ hσt (Multiplicative.toAdd.injective h0)⟩

/-- *Conjugation by an element of the class $`\operatorname{frobClass}^n` divides the tame character
by $`q^n`*: $`t(\Phi \sigma \Phi^{-1}) = q^{-n} t(\sigma)`. -/
theorem tame_conj_of_coe_eq_frobClass_pow {Φ : H} {n : ℕ}
    (hΦ : (Φ : H ⧸ D.inertia) = D.frobClass ^ n) (σ : D.inertia) :
    (D.tame (MulAut.conjNormal Φ σ)).toAdd = ((D.q : ℚ_[ℓ]) ^ n)⁻¹ * (D.tame σ).toAdd := by
  -- Replace `Φ` by the power `Φ₀ ^ n` of a Frobenius element, then induct on `n`.
  obtain ⟨Φ₀, hΦ₀⟩ := D.frobenius_nonempty
  have h : D.tame (MulAut.conjNormal Φ σ) = D.tame (MulAut.conjNormal (Φ₀ ^ n) σ) :=
    D.tame.toMonoidHom.map_conjNormal_eq_of_inv_mul_mem ((coe_eq_frobClass_pow_iff hΦ₀ Φ n).1 hΦ) σ
  rw [h]
  clear h hΦ
  induction n generalizing σ with
  | zero => rw [pow_zero, map_one, MulAut.one_apply, pow_zero, inv_one, one_mul]
  | succ n ih =>
    rw [pow_succ', map_mul, MulAut.mul_apply, D.tame_conj Φ₀ hΦ₀, ih, pow_succ', mul_inv,
      mul_assoc]

/-- *$`1` is not a Frobenius element.* -/
theorem one_notMem_frobenius : (1 : H) ∉ D.frobenius := by
  -- The twist at `Φ = 1` gives `(1 - q⁻¹) t(σ) = 0`, and `q ≠ 1`.
  intro h
  obtain ⟨σ, hσ⟩ := D.exists_toAdd_tame_ne_zero
  have hσ' := D.tame_conj 1 h σ
  rw [map_one, MulAut.one_apply, ← sub_eq_zero, ← one_sub_mul] at hσ'
  exact hσ ((mul_eq_zero.1 hσ').resolve_left (sub_ne_zero.2 (inv_ne_one.2 D.q_ne_one).symm))

/-- The Frobenius class is not trivial in $`H / \operatorname{inertia}`. -/
theorem frobClass_ne_one : D.frobClass ≠ 1 := fun h ↦
  D.one_notMem_frobenius (by rw [mem_frobenius, QuotientGroup.mk_one, h])

/-- The Frobenius coset is disjoint from inertia. -/
theorem disjoint_frobenius_inertia : Disjoint D.frobenius (D.inertia : Set H) :=
  Set.disjoint_left.2 fun Φ hΦ hI ↦ D.frobClass_ne_one <| by
    rw [← mem_frobenius.1 hΦ, (QuotientGroup.eq_one_iff Φ).2 hI]

/-- *The Frobenius class topologically generates $`H / \operatorname{inertia}`*: its integer powers
are dense. -/
theorem denseRange_zpow_frobClass : DenseRange fun n : ℤ ↦ D.frobClass ^ n := by
  obtain ⟨e, he⟩ := D.exists_continuousMulEquiv_zHat
  convert e.symm.surjective.denseRange.comp zHat.denseRange_zpow_gen e.symm.continuous
    using 2 with n
  simp [← he]

end Basic

section Ext

/-- Two local monodromy data agree when they have the same inertia, tame character, Frobenius
coset and {name}`q`. -/
@[ext]
theorem ext {D D' : LocalMonodromyDatum ℓ H} (h_inertia : D.inertia = D'.inertia)
    (h_tame : ∀ σ (hσ : σ ∈ D.inertia) (hσ' : σ ∈ D'.inertia), D.tame ⟨σ, hσ⟩ = D'.tame ⟨σ, hσ'⟩)
    (h_frobenius : D.frobenius = D'.frobenius) (h_q : D.q = D'.q) : D = D' := by
  obtain ⟨I, hI, t, ht, q, hq, hqℓ, F, hF, htF⟩ := D
  obtain ⟨I', hI', t', ht', q', hq', hqℓ', F', hF', htF'⟩ := D'
  dsimp only at h_inertia h_q
  subst h_inertia h_q
  have htt' : t = t' := ContinuousMonoidHom.ext fun σ ↦ h_tame σ σ.property σ.property
  have hFF' : F = F' := by
    have h : F.out ∈ frobenius ⟨I, hI, t, ht, q, hq, hqℓ, F, hF, htF⟩ := QuotientGroup.out_eq' F
    rw [h_frobenius] at h
    exact (QuotientGroup.out_eq' F).symm.trans h
  subst htt' hFF'
  rfl

end Ext

section Smul

/-- Rescaling the tame character of a local monodromy datum by $`c \in \mathbb{Q}_{\mathcal{l}}^x`:
the datum $`c \cdot D` has the same inertia, Frobenius coset and {name}`q`, and tame character
$`c \, t`. -/
instance : SMul ℚ_[ℓ]ˣ (LocalMonodromyDatum ℓ H) where
  smul c D :=
    { inertia := D.inertia
      isClosed_inertia := D.isClosed_inertia
      tame :=
        { toMonoidHom := (AddMonoidHom.mulLeft (c : ℚ_[ℓ])).toMultiplicative.comp D.tame
          continuous_toFun := continuous_ofAdd.comp
            (continuous_const.mul (continuous_toAdd.comp D.tame.continuous)) }
      tame_ne_one := fun h ↦
        have ⟨σ, hσ⟩ := D.exists_toAdd_tame_ne_zero
        mul_ne_zero c.ne_zero hσ (congrArg Multiplicative.toAdd (DFunLike.congr_fun h σ))
      q := D.q
      two_le_q := D.two_le_q
      coprime_q := D.coprime_q
      frobClass := D.frobClass
      exists_continuousMulEquiv_zHat := D.exists_continuousMulEquiv_zHat
      tame_conj := fun Φ hΦ σ ↦
        (congrArg ((c : ℚ_[ℓ]) * ·) (D.tame_conj Φ hΦ σ)).trans (mul_left_comm _ _ _) }

variable (c c' : ℚ_[ℓ]ˣ) (D : LocalMonodromyDatum ℓ H)

/-- Rescaling does not change inertia. -/
@[simp]
theorem smul_inertia : (c • D).inertia = D.inertia :=
  (rfl)

/-- The tame character of $`c \cdot D` is {lean}`c` times that of {lean}`D`. -/
@[simp]
theorem toAdd_smul_tame (σ : D.inertia) : ((c • D).tame σ).toAdd = c * (D.tame σ).toAdd :=
  (rfl)

/-- Rescaling does not change {name}`q`. -/
@[simp]
theorem smul_q : (c • D).q = D.q :=
  (rfl)

/-- Rescaling does not change the Frobenius class. -/
@[simp]
theorem smul_frobClass : (c • D).frobClass = D.frobClass :=
  (rfl)

/-- Rescaling does not change the Frobenius coset. -/
@[simp]
theorem smul_frobenius : (c • D).frobenius = D.frobenius :=
  (rfl)

/-- Rescaling the tame character is an action of $`\mathbb{Q}_{\mathcal{l}}^x` on local monodromy
data. -/
instance : MulAction ℚ_[ℓ]ˣ (LocalMonodromyDatum ℓ H) where
  one_smul D := LocalMonodromyDatum.ext rfl
    (fun σ hσ _ ↦ Multiplicative.toAdd.injective <| by
      rw [toAdd_smul_tame, Units.val_one, one_mul]) (smul_frobenius _ _) rfl
  mul_smul c c' D := LocalMonodromyDatum.ext rfl
    (fun σ hσ _ ↦ Multiplicative.toAdd.injective <| by
      rw [toAdd_smul_tame, toAdd_smul_tame, toAdd_smul_tame, Units.val_mul, mul_assoc])
    (by rw [smul_frobenius, smul_frobenius, smul_frobenius]) rfl

end Smul

section IsIso

/-- {lean}`α : H ≃ₜ* H'` is an *isomorphism of local monodromy data* $`D \to D'` with constant
$`c \in \mathbb{Q}_{\mathcal{l}}^x`: it carries inertia onto inertia and the Frobenius coset onto
the Frobenius coset, the two data have the same {name}`q`, and $`t' \circ \alpha = c t` on inertia.
-/
structure IsIso (D : LocalMonodromyDatum ℓ H) (D' : LocalMonodromyDatum ℓ H') (α : H ≃ₜ* H')
    (c : ℚ_[ℓ]ˣ) : Prop where
  map_mem_inertia_iff (σ : H) : α σ ∈ D'.inertia ↔ σ ∈ D.inertia
  map_mem_frobenius_iff (Φ : H) : α Φ ∈ D'.frobenius ↔ Φ ∈ D.frobenius
  q_eq : D.q = D'.q
  toAdd_tame_map (σ : H) (hσ : σ ∈ D.inertia) (hσ' : α σ ∈ D'.inertia) :
    (D'.tame ⟨α σ, hσ'⟩).toAdd = c * (D.tame ⟨σ, hσ⟩).toAdd

variable {D : LocalMonodromyDatum ℓ H} {D' : LocalMonodromyDatum ℓ H'}
  {D'' : LocalMonodromyDatum ℓ H''} {α : H ≃ₜ* H'} {β : H' ≃ₜ* H''} {c c' : ℚ_[ℓ]ˣ}

namespace IsIso

/-- An isomorphism of local monodromy data maps inertia onto inertia. -/
theorem map_inertia (h : IsIso D D' α c) : D.inertia.map (α : H →* H') = D'.inertia := by
  ext σ'
  refine ⟨?_, fun hσ' ↦ ⟨α.symm σ', ?_, by simp⟩⟩
  · rintro ⟨σ, hσ, rfl⟩
    exact (h.map_mem_inertia_iff σ).2 hσ
  · exact (h.map_mem_inertia_iff _).1 (by rwa [α.apply_symm_apply])

/-- An isomorphism of local monodromy data maps the Frobenius coset onto the Frobenius coset. -/
theorem image_frobenius (h : IsIso D D' α c) : α '' D.frobenius = D'.frobenius := by
  ext Φ'
  rw [← α.apply_symm_apply Φ', α.injective.mem_set_image, h.map_mem_frobenius_iff]

variable (D) in
/-- The identity is an isomorphism $`D \to D` with constant $`1`. -/
theorem refl : IsIso D D (ContinuousMulEquiv.refl H) 1 where
  map_mem_inertia_iff _ := Iff.rfl
  map_mem_frobenius_iff _ := Iff.rfl
  q_eq := rfl
  toAdd_tame_map _ _ _ := by simp only [ContinuousMulEquiv.refl_apply, Units.val_one, one_mul]

/-- The inverse of an isomorphism $`D \to D'` with constant {lean}`c` is an isomorphism $`D' \to D`
with constant $`c^{-1}`. -/
theorem symm (h : IsIso D D' α c) : IsIso D' D α.symm c⁻¹ where
  map_mem_inertia_iff σ' := by rw [← h.map_mem_inertia_iff, α.apply_symm_apply]
  map_mem_frobenius_iff Φ' := by rw [← h.map_mem_frobenius_iff, α.apply_symm_apply]
  q_eq := h.q_eq.symm
  toAdd_tame_map σ' hσ' hσ := by
    have h' := h.toAdd_tame_map (α.symm σ') hσ ((h.map_mem_inertia_iff _).2 hσ)
    simp only [α.apply_symm_apply] at h'
    rw [h', Units.inv_mul_cancel_left]

/-- The composite of isomorphisms $`D \to D'` and $`D' \to D''` with constants {lean}`c` and
{lean}`c'` is an isomorphism $`D \to D''` with constant $`c' \cdot c`. -/
theorem trans (h : IsIso D D' α c) (h' : IsIso D' D'' β c') :
    IsIso D D'' (α.trans β) (c' * c) where
  map_mem_inertia_iff σ := (h'.map_mem_inertia_iff (α σ)).trans (h.map_mem_inertia_iff σ)
  map_mem_frobenius_iff Φ := (h'.map_mem_frobenius_iff (α Φ)).trans (h.map_mem_frobenius_iff Φ)
  q_eq := h.q_eq.trans h'.q_eq
  toAdd_tame_map σ hσ hσ'' := by
    have hσ' := (h.map_mem_inertia_iff σ).2 hσ
    simp only [ContinuousMulEquiv.trans_apply]
    rw [h'.toAdd_tame_map _ hσ', h.toAdd_tame_map σ hσ hσ', Units.val_mul, mul_assoc]

/-- An isomorphism of local monodromy data preserves the classes of the powers of Frobenius:
{lean}`α x` lies in $`\operatorname{frobClass}'^n` exactly when {lean}`x` lies in
$`\operatorname{frobClass}^n`. -/
theorem coe_apply_eq_frobClass_pow_iff (h : IsIso D D' α c) (x : H) (n : ℕ) :
    (α x : H' ⧸ D'.inertia) = D'.frobClass ^ n ↔ (x : H ⧸ D.inertia) = D.frobClass ^ n := by
  obtain ⟨Φ, hΦ⟩ := D.frobenius_nonempty
  rw [coe_eq_frobClass_pow_iff ((h.map_mem_frobenius_iff Φ).2 hΦ), coe_eq_frobClass_pow_iff hΦ,
    ← map_pow, ← map_inv, ← map_mul, h.map_mem_inertia_iff]

/-- The constant of an isomorphism of local monodromy data is determined by the underlying group
isomorphism. -/
theorem const_eq (h : IsIso D D' α c) (h' : IsIso D D' α c') : c = c' := by
  obtain ⟨σ, hσ⟩ := D.exists_toAdd_tame_ne_zero
  have hσ' := (h.map_mem_inertia_iff σ).2 σ.property
  exact Units.ext <| mul_right_cancel₀ hσ <|
    (h.toAdd_tame_map σ σ.property hσ').symm.trans (h'.toAdd_tame_map σ σ.property hσ')

variable (c') in
/-- An isomorphism $`D \to D'` with constant {lean}`c` is an isomorphism $`D \to c' \cdot D'` with
constant $`c' \cdot c`. -/
theorem smul_right (h : IsIso D D' α c) : IsIso D (c' • D') α (c' * c) where
  map_mem_inertia_iff := h.map_mem_inertia_iff
  map_mem_frobenius_iff := h.map_mem_frobenius_iff
  q_eq := h.q_eq
  toAdd_tame_map σ hσ hσ' := by
    rw [toAdd_smul_tame, h.toAdd_tame_map σ hσ hσ', Units.val_mul, mul_assoc]

variable (c') in
/-- An isomorphism $`D \to D'` with constant {lean}`c` is an isomorphism $`c' \cdot D \to D'` with
constant $`c \cdot c'^{-1}`. -/
theorem smul_left (h : IsIso D D' α c) : IsIso (c' • D) D' α (c * c'⁻¹) where
  map_mem_inertia_iff := h.map_mem_inertia_iff
  map_mem_frobenius_iff := h.map_mem_frobenius_iff
  q_eq := h.q_eq
  toAdd_tame_map σ hσ hσ' := by
    rw [toAdd_smul_tame, h.toAdd_tame_map σ hσ hσ', Units.val_mul, mul_assoc,
      Units.inv_mul_cancel_left]

end IsIso

variable (c : ℚ_[ℓ]ˣ) (D : LocalMonodromyDatum ℓ H)

/-- The identity is an isomorphism $`D \to c \cdot D` with constant {lean}`c`. -/
theorem isIso_refl_smul : IsIso D (c • D) (ContinuousMulEquiv.refl H) c where
  map_mem_inertia_iff _ := Iff.rfl
  map_mem_frobenius_iff _ := Iff.rfl
  q_eq := rfl
  toAdd_tame_map _ _ _ := by simp only [ContinuousMulEquiv.refl_apply, toAdd_smul_tame]

/-- The identity is an isomorphism $`c \cdot D \to D` with constant $`c^{-1}`. -/
theorem isIso_smul_refl : IsIso (c • D) D (ContinuousMulEquiv.refl H) c⁻¹ where
  map_mem_inertia_iff _ := Iff.rfl
  map_mem_frobenius_iff _ := Iff.rfl
  q_eq := rfl
  toAdd_tame_map _ _ _ := by
    simp only [ContinuousMulEquiv.refl_apply]
    rw [toAdd_smul_tame, Units.inv_mul_cancel_left]

/-- The identity is an isomorphism $`D \to c \cdot D` with constant {lean}`c'` exactly when
$`c' = c`; for instance, it is not an isomorphism $`D \to \mathcal{l} \cdot D` with constant $`1`.
-/
theorem isIso_refl_smul_iff : IsIso D (c • D) (ContinuousMulEquiv.refl H) c' ↔ c' = c :=
  ⟨fun h ↦ h.const_eq (isIso_refl_smul c D), fun h ↦ h ▸ isIso_refl_smul c D⟩

end IsIso

end LocalMonodromyDatum

end TauCeti
