/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.ZMod.Injective
public import TauCeti.Data.ZMod.MulCastHom
public import TauCeti.GroupTheory.Torsion.Basic
public import TauCeti.NumberTheory.Padics.RingHoms
public import TauCeti.RepresentationTheory.Homological.ContCohomology.ExplicitFunctoriality
public import TauCeti.RepresentationTheory.Homological.ContCohomology.ShortExact
public import TauCeti.Topology.Algebra.Group.Profinite.ProP.PadicUnits
import scripts.DocRoles

set_option doc.verso true

/-!
# The twisted coefficients $`I(\chi)/p^i` of a $`p`-adic character

Let $`G` be a topological group and $`\chi \colon G \to \mathbb{Z}_p^\times` a continuous character.
For each $`i`, the finite discrete module $`I(\chi)/p^i` is $`\mathbb{Z}/p^i` with $`G` acting by
$`g \cdot x = \chi(g) x`, the action being through the truncation
$`\operatorname{charScalar}(\chi, i, g)` of $`\chi g` modulo $`p^i`. The reductions
$`I(\chi)/p^i \to I(\chi)/p^j` for $`j \le i` are equivariant and surjective, and form a compatible
system. Dually, multiplication by $`p^j` is an equivariant injection
$`I(\chi)/p^i \to I(\chi)/p^{i+j}`, and the two fit into the short exact sequences

```
0 → I(χ)/pⁱ → I(χ)/pⁱ⁺ʲ → I(χ)/pʲ → 0
```

of discrete $`G`-modules, whose long exact cohomology sequences relate the cohomology of the levels.
These are the coefficient modules of Labute's prescription property of a character and of the
twisted duality $`M^\vee(\chi) = \operatorname{Hom}(M, I(\chi)/p^i)`.

The coefficient module is placed in the universe of $`G`, as a structure wrapping
{forward_lean}`ZMod (p ^ i)`, because the universal property of a free pro-$`p` group lifts maps
into groups of the universe of its generators. $`I(\chi)/p` is $`\operatorname{ZModTwist}(\chi, 1)`,
the module at $`i = 1`, with carrier {forward_lean}`ZMod (p ^ 1)`.

## Main definitions

* {forward}`TauCeti.charScalar`: the scalar $`\chi(g) \bmod p^i` by which $`g` acts, as a monoid
  homomorphism from $`G` to {forward_lean}`ZMod (p ^ i)`.
* {forward}`TauCeti.ZModTwist`: the twisted module $`I(\chi)/p^i`, a finite discrete $`G`-module
  with continuous action; {forward}`TauCeti.ZModTwist.equiv` identifies it additively with
  {forward_lean}`ZMod (p ^ i)`.
* {forward}`TauCeti.ZModTwist.reduce`: the equivariant reduction $`I(\chi)/p^i \to I(\chi)/p^j` for
  $`j \le i`, with {forward}`TauCeti.ZModTwist.reduce_self` and
  {forward}`TauCeti.ZModTwist.reduce_reduce` its identity and composition laws.
* {forward}`TauCeti.ZModTwist.mulPow`: the equivariant multiplication by $`p^j`,
  $`I(\chi)/p^i \to I(\chi)/p^n` for $`i + j = n`, with {forward}`TauCeti.ZModTwist.mulPow_zero` and
  {forward}`TauCeti.ZModTwist.mulPow_mulPow` its identity and composition laws.
* {forward}`TauCeti.ZModTwist.shortExact`: the short exact sequence
  $`0 \to I(\chi)/p^i \to I(\chi)/p^n \to I(\chi)/p^j \to 0` of discrete $`G`-modules, for
  $`i + j = n`.

## Main results

* {forward}`TauCeti.ZModTwist.isProP_multiplicative`: $`I(\chi)/p^i` is pro-$`p`.
* {forward}`TauCeti.ZModTwist.moduleBaer`: $`I(\chi)/p^i` satisfies Baer's criterion over
  $`\mathbb{Z}/p^i`, so that $`\operatorname{Hom}(-, I(\chi)/p^i)` is exact on the modules killed by
  $`p^i` and the twisted dual $`M^\vee(\chi)` of a short exact sequence of such modules is again
  short exact ({name}`TauCeti.ContCohomology.DiscreteShortExact.dual`).
* {forward}`TauCeti.IsProP.charScalar_one_eq_one`,
  {forward}`TauCeti.IsProP.smul_zModTwist_one_eq_self`: a pro-$`p` group acts trivially on the
  bottom level $`I(\chi)/p`, because a continuous character of a pro-$`p` group takes principal-unit
  values.
* {forward}`TauCeti.ZModTwist.reduce_surjective`: the reductions are surjective.
* {forward}`TauCeti.ZModTwist.mulPow_injective`: the multiplications are injective.
* {forward}`TauCeti.ZModTwist.reduce_mulPow_eq_mulPow_reduce`: the reductions commute with the
  multiplications, and {forward}`TauCeti.ZModTwist.explicitCoeff1_reduce_explicitCoeff1_mulPow` is
  the induced commutation on $`H^1`.
* {forward}`TauCeti.ZModTwist.mulPow_reduce`: multiplying by $`p^j` after reducing from level
  $`i + j` to level $`i` is multiplication by $`p^j`, and
  {forward}`TauCeti.ZModTwist.explicitCoeff2_mulPow_explicitCoeff2_reduce` is the induced identity
  on $`H^2`.
* {forward}`TauCeti.ZModTwist.pow_nsmul_eq_zero`, {forward}`TauCeti.ZModTwist.isAddPGroup`: $`p^i`
  kills $`I(\chi)/p^i`, which is therefore $`p`-primary torsion;
  {forward}`TauCeti.ZModTwist.exists_mulPow_eq_of_nsmul_eq_zero`: the $`p^i`-torsion of
  $`I(\chi)/p^{i+j}` is the image of $`I(\chi)/p^i` under multiplication by $`p^j`.
* {forward}`TauCeti.ZModTwist.smul_internalHom_eq_self`: the conjugation action on the homomorphisms
  $`I(\chi)/p^i \to I(\chi)/p^n` between two twists is trivial, so all of them are invariant
  ({forward}`TauCeti.ZModTwist.H0_internalHom_eq_top`), and
  {forward}`TauCeti.ZModTwist.surjective_explicitCoeff0_precomp_mulPow`: every invariant
  homomorphism $`I(\chi)/p^i \to I(\chi)/p^n` extends along the multiplication by $`p^j` to an
  invariant endomorphism of $`I(\chi)/p^n`.

## References

* J. P. Labute, _Classification of Demushkin groups_, Canad. J. Math. 19 (1967), 106–132, §2.
-/

public section

namespace TauCeti

universe u

variable {p : ℕ} [Fact p.Prime] {G : Type u} [Group G] [TopologicalSpace G]

/-! ### The scalar of the action -/

/-- The scalar by which $`g` acts on $`I(\chi)/p^i`: the truncation of $`\chi g` modulo $`p^i`, as a
monoid homomorphism into the multiplicative monoid of {lean}`ZMod (p ^ i)`. -/
noncomputable def charScalar (χ : G →ₜ* ℤ_[p]ˣ) (i : ℕ) : G →* ZMod (p ^ i) :=
  ((PadicInt.toZModPow i : ℤ_[p] →+* ZMod (p ^ i)) : ℤ_[p] →* ZMod (p ^ i)).comp
    ((Units.coeHom ℤ_[p]).comp χ.toMonoidHom)

variable (χ : G →ₜ* ℤ_[p]ˣ) (i : ℕ)

/-- The scalar of the action of {lean}`g` is the truncation of {lean}`χ g` modulo $`p^i`. -/
@[simp]
theorem charScalar_apply (g : G) : charScalar χ i g = PadicInt.toZModPow i (χ g : ℤ_[p]) :=
  (rfl)

/-- The scalar of the action depends continuously on the group element, because {lean}`χ` and the
truncation modulo $`p^i` are continuous. -/
theorem continuous_charScalar : Continuous (charScalar χ i) :=
  (PadicInt.continuous_toZModPow i).comp (Units.continuous_val.comp χ.continuous)

/-- The scalar of the action is a unit, being the reduction of a {lean}`p`-adic unit. -/
theorem isUnit_charScalar (g : G) : IsUnit (charScalar χ i g) :=
  (χ g).isUnit.map (PadicInt.toZModPow i)

variable {i}

-- Not `@[simp]`: Mathlib's simp lemma `ZMod.castHom_apply` rewrites the left-hand side to
-- `(charScalar χ i g).cast` first, so the tagged lemma fails the `simpNF` linter.
/-- The scalars at different levels are compatible under reduction: the scalar at level {lean}`i`
reduces modulo $`p^j` to the scalar at level $`j \le i`. -/
theorem castHom_charScalar {j : ℕ} (h : j ≤ i) (g : G) :
    ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ j)) (charScalar χ i g) = charScalar χ j g :=
  RingHom.congr_fun (PadicInt.zmod_cast_comp_toZModPow j i h) _

variable (i)

/-! ### The twisted module -/

/-- *The twisted module $`I(\chi)/p^i`*: the additive group {lean}`ZMod (p ^ i)`, placed in the
universe of {lean}`G`, on which $`g` acts by multiplication by the scalar
$`\operatorname{charScalar}(\chi, i, g)`. The character is a parameter of the type so that the
action can be an instance. -/
@[ext]
structure ZModTwist (χ : G →ₜ* ℤ_[p]ˣ) (i : ℕ) : Type u where
  /-- The underlying residue class modulo $`p^i`. -/
  val : ZMod (p ^ i)

namespace ZModTwist

instance : AddCommGroup (ZModTwist χ i) :=
  Equiv.addCommGroup ⟨val, mk, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- The identification of $`I(\chi)/p^i` with {lean}`ZMod (p ^ i)` as an additive group, forgetting
the action. -/
def equiv : ZModTwist χ i ≃+ ZMod (p ^ i) where
  toFun := val
  invFun := mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

@[simp] theorem equiv_apply (x : ZModTwist χ i) : equiv χ i x = x.val := (rfl)

@[simp] theorem equiv_symm_apply (x : ZMod (p ^ i)) : (equiv χ i).symm x = ⟨x⟩ := (rfl)

@[simp] theorem val_zero : (0 : ZModTwist χ i).val = 0 := (rfl)

@[simp] theorem val_add (x y : ZModTwist χ i) : (x + y).val = x.val + y.val := (rfl)

@[simp] theorem val_neg (x : ZModTwist χ i) : (-x).val = -x.val := (rfl)

@[simp] theorem val_sub (x y : ZModTwist χ i) : (x - y).val = x.val - y.val := (rfl)

@[simp] theorem val_nsmul (k : ℕ) (x : ZModTwist χ i) : (k • x).val = k • x.val :=
  map_nsmul (equiv χ i) k x

/-- $`p^i` kills $`I(\chi)/p^i`. -/
@[simp]
theorem pow_nsmul_eq_zero (x : ZModTwist χ i) : p ^ i • x = 0 :=
  (equiv χ i).injective (by rw [map_nsmul, map_zero, nsmul_eq_mul, ZMod.natCast_self, zero_mul])

/-- $`I(\chi)/p^i` is {lean}`p`-primary torsion. -/
theorem isAddPGroup : IsAddPGroup p (ZModTwist χ i) :=
  fun x ↦ ⟨i, pow_nsmul_eq_zero χ i x⟩

instance : TopologicalSpace (ZModTwist χ i) := ⊥

instance : DiscreteTopology (ZModTwist χ i) := ⟨rfl⟩

instance : Finite (ZModTwist χ i) := Finite.of_equiv _ (equiv χ i).symm.toEquiv

/-- $`I(\chi)/p^i` is a $`\mathbb{Z}/p^i`-module, being killed by $`p^i`
({name}`AddCommGroup.zmodModule`); {name}`equiv` is $`\mathbb{Z}/p^i`-linear for it, as every
additive homomorphism of $`\mathbb{Z}/p^i`-modules is, and the scalar $`c` acts on the residue class
{name}`TauCeti.ZModTwist.val` of $`x` by multiplication ({forward}`val_zmod_smul`). -/
instance : Module (ZMod (p ^ i)) (ZModTwist χ i) :=
  AddCommGroup.zmodModule fun x => (equiv χ i).injective <| by
    rw [map_nsmul, map_zero, equiv_apply, ZModModule.char_nsmul_eq_zero]

@[simp]
theorem val_zmod_smul (c : ZMod (p ^ i)) (x : ZModTwist χ i) : (c • x).val = c * x.val := by
  rw [← equiv_apply, ZMod.map_smul, equiv_apply, smul_eq_mul]

/-- *$`I(\chi)/p^i` is an injective $`\mathbb{Z}/p^i`-module*, in the form of Baer's criterion: it
is $`\mathbb{Z}/p^i` as a $`\mathbb{Z}/p^i`-module, which is self-injective
({name}`Module.Baer.of_addEquiv_zmod`). Hence $`\operatorname{Hom}(-, I(\chi)/p^i)` is exact on the
modules killed by $`p^i`, which is what makes the twisted dual
$`M \mapsto \operatorname{Hom}(M, I(\chi)/p^i)` exact on short exact sequences of such modules
({name}`TauCeti.InternalHom.precomp_surjective_of_baer`). -/
theorem moduleBaer : Module.Baer (ZMod (p ^ i)) (ZModTwist χ i) :=
  Module.Baer.of_addEquiv_zmod (equiv χ i)

/-- {lean}`G` acts on $`I(\chi)/p^i` through the scalar {lean}`charScalar χ i`. -/
noncomputable instance : SMul G (ZModTwist χ i) where
  smul g x := ⟨charScalar χ i g * x.val⟩

@[simp]
theorem val_smul (g : G) (x : ZModTwist χ i) : (g • x).val = charScalar χ i g * x.val :=
  (rfl)

/-- The action of {lean}`G` on $`I(\chi)/p^i` through the scalar {lean}`charScalar χ i` is
distributive. -/
noncomputable instance : DistribMulAction G (ZModTwist χ i) where
  one_smul x := ZModTwist.ext (by simp)
  mul_smul g h x := ZModTwist.ext (by simp [mul_assoc])
  smul_zero g := ZModTwist.ext (by simp)
  smul_add g x y := ZModTwist.ext (by simp [mul_add])

/-- The action of {lean}`G` on the discrete module $`I(\chi)/p^i` is continuous, because the scalar
{lean}`charScalar χ i` is. -/
instance : ContinuousSMul G (ZModTwist χ i) where
  continuous_smul :=
    (continuous_of_discreteTopology (f := fun q : ZMod (p ^ i) × ZModTwist χ i ↦
      (⟨q.1 * q.2.val⟩ : ZModTwist χ i))).comp
      (((continuous_charScalar χ i).comp continuous_fst).prodMk continuous_snd)

/-- $`I(\chi)/p^i`, with its discrete topology, is pro-{lean}`p`: it is the discrete cyclic group
$`\mathbb{Z}/p^i`. -/
theorem isProP_multiplicative : IsProP p (Multiplicative (ZModTwist χ i)) :=
  (isProP_multiplicative_zmod_pow p i).of_equiv
    ⟨AddEquiv.toMultiplicative (equiv χ i).symm, continuous_of_discreteTopology,
      continuous_of_discreteTopology⟩

variable {i}

/-- *The reduction $`I(\chi)/p^i \to I(\chi)/p^j`* for $`j \le i`, an equivariant additive
homomorphism. -/
def reduce {j : ℕ} (h : j ≤ i) : ZModTwist χ i →+[G] ZModTwist χ j where
  toFun x := ⟨ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ j)) x.val⟩
  map_smul' g x :=
    ZModTwist.ext (by simp only [val_smul, map_mul, castHom_charScalar χ h, MonoidHom.id_apply])
  map_zero' := ZModTwist.ext (by simp only [val_zero, map_zero])
  map_add' x y := ZModTwist.ext (by simp only [val_add, map_add])

@[simp]
theorem val_reduce {j : ℕ} (h : j ≤ i) (x : ZModTwist χ i) :
    (reduce χ h x).val = ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ j)) x.val :=
  (rfl)

/-- The reduction from a level to itself is the identity. -/
@[simp]
theorem reduce_self (x : ZModTwist χ i) : reduce χ le_rfl x = x :=
  ZModTwist.ext (by rw [val_reduce, ZMod.castHom_self, RingHom.id_apply])

/-- Two successive reductions compose to the reduction between the outer levels. -/
@[simp]
theorem reduce_reduce {j k : ℕ} (h₁ : j ≤ i) (h₂ : k ≤ j) (x : ZModTwist χ i) :
    reduce χ h₂ (reduce χ h₁ x) = reduce χ (h₂.trans h₁) x :=
  ZModTwist.ext (RingHom.congr_fun (ZMod.castHom_comp (pow_dvd_pow p h₂) (pow_dvd_pow p h₁)) _)

/-- The reduction $`I(\chi)/p^i \to I(\chi)/p^j` is surjective: every residue class modulo $`p^j`
lifts to a residue class modulo $`p^i`. -/
theorem reduce_surjective {j : ℕ} (h : j ≤ i) : Function.Surjective (reduce χ h) := fun y ↦ by
  obtain ⟨x, hx⟩ := ZMod.castHom_surjective (pow_dvd_pow p h) y.val
  exact ⟨⟨x⟩, ZModTwist.ext hx⟩

/-! ### The trivial module at level zero -/

/-- $`I(\chi)/p^0 = \mathbb{Z}/1` is trivial. -/
instance : Subsingleton (ZModTwist χ 0) :=
  have : Subsingleton (ZMod (p ^ 0)) := ZMod.subsingleton_iff.2 (pow_zero p)
  (equiv χ 0).toEquiv.subsingleton

/-! ### Multiplication by $`p^j` -/

variable {j n : ℕ}

/-- *Multiplication by $`p^j`, a $`G`-equivariant additive homomorphism from $`I(\chi)/p^i` to
$`I(\chi)/p^n`* for $`i + j = n`. It is equivariant because the scalar of the action at level
{lean}`n` reduces to the scalar at level {lean}`i`. -/
def mulPow (h : i + j = n) : ZModTwist χ i →+[G] ZModTwist χ n where
  toFun x := ⟨ZMod.mulCastHom (p ^ j) ((pow_add p i j).symm.trans (congrArg (p ^ ·) h)) x.val⟩
  map_smul' g x := ZModTwist.ext (by
    simp only [val_smul, MonoidHom.id_apply]
    rw [← castHom_charScalar χ (Nat.le.intro h) g, ZMod.mulCastHom_castHom_mul])
  map_zero' := ZModTwist.ext (by simp only [val_zero, map_zero])
  map_add' _ _ := ZModTwist.ext (by simp only [val_add, map_add])

/-- The residue class of $`p^j x` is $`p^j` times the residue class of {lean}`x`. -/
@[simp]
theorem val_mulPow (h : i + j = n) (x : ZModTwist χ i) :
    (mulPow χ h x).val =
      ZMod.mulCastHom (p ^ j) ((pow_add p i j).symm.trans (congrArg (p ^ ·) h)) x.val :=
  (rfl)

/-- Multiplication by $`p^j` is injective on $`I(\chi)/p^i`. -/
theorem mulPow_injective (h : i + j = n) : Function.Injective (mulPow χ h) := fun _ _ hxy ↦
  ZModTwist.ext
    (ZMod.mulCastHom_injective _ _ (pow_ne_zero j (Fact.out : p.Prime).ne_zero) (congrArg val hxy))

/-- Multiplication by $`p^0` is the identity. -/
@[simp]
theorem mulPow_zero : mulPow χ (Nat.add_zero i) = DistribMulActionHom.id G :=
  DistribMulActionHom.ext fun x ↦ ZModTwist.ext <| by
    simp only [val_mulPow, DistribMulActionHom.id_apply, pow_zero, ZMod.mulCastHom_one,
      AddMonoidHom.id_apply]

/-- Two successive multiplications, by $`p^j` and then by $`p^k`, compose to the multiplication by
$`p^{j+k}`. The index equation of the composite is taken as a hypothesis, so that any proof of it
may be used. -/
theorem mulPow_mulPow {k m : ℕ} (h : i + j = n) (h' : n + k = m) (h'' : i + (j + k) = m)
    (x : ZModTwist χ i) : mulPow χ h' (mulPow χ h x) = mulPow χ h'' x :=
  ZModTwist.ext <| by
    rw [val_mulPow, val_mulPow, val_mulPow,
      ZMod.mulCastHom_mulCastHom _ _ _ _ (by rw [← pow_add, ← pow_add, h''])]
    simp only [pow_add]

/-- The reduction modulo $`p^j` kills the image of the multiplication by $`p^j`. -/
@[simp]
theorem reduce_mulPow (h : i + j = n) (x : ZModTwist χ i) :
    reduce χ (Nat.le.intro ((Nat.add_comm j i).trans h)) (mulPow χ h x) = 0 :=
  ZModTwist.ext (ZMod.castHom_mulCastHom _ _ x.val)

/-- Multiplying by $`p^j` after reducing from level {lean}`n` to level {lean}`i`, $`i + j = n`, is
multiplication by $`p^j` on $`I(\chi)/p^n`. -/
@[simp]
theorem mulPow_reduce (h : i + j = n) (y : ZModTwist χ n) :
    mulPow χ h (reduce χ (Nat.le.intro h) y) = p ^ j • y := by
  obtain ⟨a, ha⟩ := ZMod.intCast_surjective y.val
  refine ZModTwist.ext ?_
  rw [val_mulPow, val_reduce, val_nsmul, ← ha, map_intCast, ZMod.mulCastHom_intCast, nsmul_eq_mul,
    mul_comm]

/-- The reductions commute with the multiplications: reducing $`p^j x` from level {lean}`n` to level
{lean}`n'` is $`p^j` times the reduction of {lean}`x` from level {lean}`i` to level {lean}`i'`, when
$`i + j = n` and $`i' + j = n'`. -/
theorem reduce_mulPow_eq_mulPow_reduce {i' n' : ℕ} (h : i + j = n) (h' : i' + j = n') (hi : i' ≤ i)
    (hn : n' ≤ n) (x : ZModTwist χ i) :
    reduce χ hn (mulPow χ h x) = mulPow χ h' (reduce χ hi x) :=
  ZModTwist.ext (ZMod.castHom_mulCastHom_eq_mulCastHom_castHom _ _ _ _ _ x.val)

/-- Two successive reductions compose to the reduction between the outer levels, as equivariant
homomorphisms. -/
theorem reduce_comp_reduce {j k : ℕ} (h₁ : j ≤ i) (h₂ : k ≤ j) :
    (reduce χ h₂).comp (reduce χ h₁) = reduce χ (h₂.trans h₁) :=
  DistribMulActionHom.ext (reduce_reduce χ h₁ h₂)

/-- {name}`reduce_mulPow_eq_mulPow_reduce`, as an equality of equivariant homomorphisms. -/
theorem reduce_comp_mulPow {i' n' : ℕ} (h : i + j = n) (h' : i' + j = n') (hi : i' ≤ i)
    (hn : n' ≤ n) : (reduce χ hn).comp (mulPow χ h) = (mulPow χ h').comp (reduce χ hi) :=
  DistribMulActionHom.ext (reduce_mulPow_eq_mulPow_reduce χ h h' hi hn)

/-! ### The short exact sequences $`0 \to I(\chi)/p^i \to I(\chi)/p^{i+j} \to I(\chi)/p^j \to 0` -/

open ContCohomology

/-- *The short exact sequence $`0 \to I(\chi)/p^i \to I(\chi)/p^n \to I(\chi)/p^j \to 0`* of
discrete {lean}`G`-modules, for $`i + j = n`: multiplication by $`p^j` followed by reduction modulo
$`p^j`. -/
def shortExact (h : i + j = n) :
    DiscreteShortExact G (ZModTwist χ i) (ZModTwist χ n) (ZModTwist χ j) where
  incl := mulPow χ h
  proj := reduce χ (Nat.le.intro ((Nat.add_comm j i).trans h))
  incl_equivariant := (mulPow χ h).map_smul
  proj_equivariant := (reduce χ (Nat.le.intro ((Nat.add_comm j i).trans h))).map_smul
  incl_injective := mulPow_injective χ h
  proj_surjective := reduce_surjective χ (Nat.le.intro ((Nat.add_comm j i).trans h))
  exact y := by
    constructor
    · intro hy
      obtain ⟨a, ha⟩ := (ZMod.exact_mulCastHom_castHom (p ^ j)
        ((pow_add p i j).symm.trans (congrArg (p ^ ·) h)) y.val).1 (congrArg val hy)
      exact ⟨⟨a⟩, ZModTwist.ext ha⟩
    · rintro ⟨x, rfl⟩
      exact ZModTwist.ext (ZMod.castHom_mulCastHom _ _ x.val)

/-- The inclusion of {name}`shortExact` multiplies by $`p^j`. -/
@[simp]
theorem shortExact_incl_apply (h : i + j = n) (x : ZModTwist χ i) :
    (shortExact χ h).incl x = mulPow χ h x :=
  congrFun (DistribMulActionHom.coe_fn_coe (mulPow χ h)) x

/-- The projection of {name}`shortExact` reduces modulo $`p^j`. -/
@[simp]
theorem shortExact_proj_apply (h : i + j = n) (y : ZModTwist χ n) :
    (shortExact χ h).proj y = reduce χ (Nat.le.intro ((Nat.add_comm j i).trans h)) y :=
  congrFun (DistribMulActionHom.coe_fn_coe (reduce χ _)) y

/-- The inclusion of {name}`shortExact` is the multiplication by $`p^j`. -/
theorem shortExact_inclDistribMulActionHom (h : i + j = n) :
    (shortExact χ h).inclDistribMulActionHom = mulPow χ h :=
  DistribMulActionHom.ext fun x ↦
    ((shortExact χ h).inclDistribMulActionHom_apply x).trans (shortExact_incl_apply χ h x)

/-- The projection of {name}`shortExact` is the reduction modulo $`p^j`. -/
theorem shortExact_projDistribMulActionHom (h : i + j = n) :
    (shortExact χ h).projDistribMulActionHom =
      reduce χ (Nat.le.intro ((Nat.add_comm j i).trans h)) :=
  DistribMulActionHom.ext fun y ↦
    ((shortExact χ h).projDistribMulActionHom_apply y).trans (shortExact_proj_apply χ h y)

/-- *The $`p^i`-torsion of $`I(\chi)/p^n` is the image of $`I(\chi)/p^i`*, for $`i + j = n`: an
element killed by $`p^i` is a multiple of $`p^j`. -/
theorem exists_mulPow_eq_of_nsmul_eq_zero (h : i + j = n) {y : ZModTwist χ n}
    (hy : p ^ i • y = 0) : ∃ x : ZModTwist χ i, mulPow χ h x = y := by
  have h' : j + i = n := (Nat.add_comm j i).trans h
  have hred : reduce χ (Nat.le.intro h') y = 0 :=
    mulPow_injective χ h' (by rw [mulPow_reduce, map_zero, hy])
  obtain ⟨x, hx⟩ := ((shortExact χ h).exact y).1 (by rwa [shortExact_proj_apply])
  exact ⟨x, by rwa [shortExact_incl_apply] at hx⟩

/-! ### Homomorphisms between two twists

A group element $`g` acts on every level $`I(\chi)/p^i` with $`i \le n` as the natural number
representing $`\chi(g) \bmod p^n`, so an additive homomorphism between two twists commutes with the
action: the conjugation action on $`\operatorname{Hom}(I(\chi)/p^i, I(\chi)/p^n)` is trivial, and
every such homomorphism is invariant. With Baer's criterion for $`I(\chi)/p^n`, every invariant
homomorphism $`I(\chi)/p^i \to I(\chi)/p^n` is then the restriction along the multiplication by
$`p^j` of an invariant endomorphism of $`I(\chi)/p^n`. -/

/-- At every level $`i \le n`, {lean}`g` acts on $`I(\chi)/p^i` as the natural number
representing $`\chi(g) \bmod p^n`. -/
theorem smul_eq_nsmul_val_charScalar (h : i ≤ n) (g : G) (x : ZModTwist χ i) :
    g • x = (charScalar χ n g).val • x := by
  have : NeZero (p ^ n) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  ext
  rw [val_smul, val_nsmul, nsmul_eq_mul, ZMod.natCast_val,
    ← ZMod.castHom_apply (h := pow_dvd_pow p h), castHom_charScalar χ h g]

/-- *The conjugation action on the homomorphisms between two twists is trivial*: {lean}`g` acts on
$`I(\chi)/p^i` and on $`I(\chi)/p^n` by one and the same natural number, with which every additive
homomorphism commutes. -/
@[simp]
theorem smul_internalHom_eq_self (g : G) (φ : InternalHom G (ZModTwist χ i) (ZModTwist χ n)) :
    g • φ = φ :=
  InternalHom.smul_eq_self_iff.2 fun x ↦ by
    rw [smul_eq_nsmul_val_charScalar χ (le_max_left i n) g, map_nsmul,
      smul_eq_nsmul_val_charScalar χ (le_max_right i n) g]

/-- Every homomorphism between two twists is invariant. -/
@[simp]
theorem H0_internalHom_eq_top : H0 G (InternalHom G (ZModTwist χ i) (ZModTwist χ n)) = ⊤ :=
  H0_eq_top_of_smul_eq_self (smul_internalHom_eq_self χ)

/-- *Every invariant homomorphism $`I(\chi)/p^i \to I(\chi)/p^n` is the restriction along the
multiplication by $`p^j` of an invariant endomorphism of $`I(\chi)/p^n`*, for $`i + j = n`: an
extension exists by Baer's criterion for $`I(\chi)/p^n` over $`\mathbb{Z}/p^n`, and it is invariant
because every endomorphism of a twist is. -/
theorem surjective_explicitCoeff0_precomp_mulPow (h : i + j = n) :
    Function.Surjective (explicitCoeff0 G (InternalHom G (ZModTwist χ n) (ZModTwist χ n))
      (InternalHom.precomp G (mulPow χ h) (N := ZModTwist χ n))) := fun φ ↦ by
  obtain ⟨ψ, hψ⟩ := InternalHom.precomp_surjective_of_baer (moduleBaer χ n) (pow_nsmul_eq_zero χ n)
    (mulPow_injective χ h) (φ : InternalHom G (ZModTwist χ i) (ZModTwist χ n))
  exact ⟨⟨ψ, (FixedPoints.mem_addSubgroup G _ ψ).2 fun g ↦ smul_internalHom_eq_self χ g ψ⟩,
    Subtype.ext ((coe_explicitCoeff0 G _ _ _).trans hψ)⟩

/-! ### The induced maps on $`H^1`

The reductions and multiplications induce maps on the explicit first continuous cohomology, and
their composition laws pass to those maps. Both continuity proofs are the generic
{name}`continuous_of_discreteTopology`, which is what lets an equality of coefficient maps be
transported across {name}`explicitCoeff1` by {name}`congrArg`. -/

/-- Two successive reductions on $`H^1` compose to the reduction between the outer levels. -/
theorem explicitCoeff1_reduce_explicitCoeff1_reduce {j k : ℕ} (h₁ : j ≤ i) (h₂ : k ≤ j)
    (x : H1 G (ZModTwist χ i)) :
    explicitCoeff1 G (ZModTwist χ j) (reduce χ h₂) continuous_of_discreteTopology
        (explicitCoeff1 G (ZModTwist χ i) (reduce χ h₁) continuous_of_discreteTopology x) =
      explicitCoeff1 G (ZModTwist χ i) (reduce χ (h₂.trans h₁))
        continuous_of_discreteTopology x := by
  rw [← AddMonoidHom.comp_apply, ← explicitCoeff1_comp]
  exact congrArg (fun f : ZModTwist χ i →+[G] ZModTwist χ k ↦
    explicitCoeff1 G (ZModTwist χ i) f continuous_of_discreteTopology x)
    (reduce_comp_reduce χ h₁ h₂)

/-- On $`H^1`, reducing after multiplying by $`p^j` is multiplying by $`p^j` after reducing. -/
theorem explicitCoeff1_reduce_explicitCoeff1_mulPow {i' n' : ℕ} (h : i + j = n) (h' : i' + j = n')
    (hi : i' ≤ i) (hn : n' ≤ n) (x : H1 G (ZModTwist χ i)) :
    explicitCoeff1 G (ZModTwist χ n) (reduce χ hn) continuous_of_discreteTopology
        (explicitCoeff1 G (ZModTwist χ i) (mulPow χ h) continuous_of_discreteTopology x) =
      explicitCoeff1 G (ZModTwist χ i') (mulPow χ h') continuous_of_discreteTopology
        (explicitCoeff1 G (ZModTwist χ i) (reduce χ hi) continuous_of_discreteTopology x) := by
  rw [← AddMonoidHom.comp_apply, ← explicitCoeff1_comp, ← AddMonoidHom.comp_apply,
    ← explicitCoeff1_comp]
  exact congrArg (fun f : ZModTwist χ i →+[G] ZModTwist χ n' ↦
    explicitCoeff1 G (ZModTwist χ i) f continuous_of_discreteTopology x)
    (reduce_comp_mulPow χ h h' hi hn)

/-! ### The induced maps on $`H^2` -/

section DegreeTwo

variable [ContinuousMul G]

/-- Two successive reductions on $`H^2` compose to the reduction between the outer levels. -/
theorem explicitCoeff2_reduce_explicitCoeff2_reduce {j k : ℕ} (h₁ : j ≤ i) (h₂ : k ≤ j)
    (x : H2 G (ZModTwist χ i)) :
    explicitCoeff2 G (ZModTwist χ j) (reduce χ h₂) continuous_of_discreteTopology
        (explicitCoeff2 G (ZModTwist χ i) (reduce χ h₁) continuous_of_discreteTopology x) =
      explicitCoeff2 G (ZModTwist χ i) (reduce χ (h₂.trans h₁))
        continuous_of_discreteTopology x := by
  rw [← AddMonoidHom.comp_apply, ← explicitCoeff2_comp]
  exact congrArg (fun f : ZModTwist χ i →+[G] ZModTwist χ k ↦
    explicitCoeff2 G (ZModTwist χ i) f continuous_of_discreteTopology x)
    (reduce_comp_reduce χ h₁ h₂)

/-- On $`H^2`, multiplying by $`p^j` after reducing from level {lean}`n` to level {lean}`i`,
$`i + j = n`, is multiplication by $`p^j`. -/
theorem explicitCoeff2_mulPow_explicitCoeff2_reduce (h : i + j = n) (x : H2 G (ZModTwist χ n)) :
    explicitCoeff2 G (ZModTwist χ i) (mulPow χ h) continuous_of_discreteTopology
        (explicitCoeff2 G (ZModTwist χ n) (reduce χ (Nat.le.intro h))
          continuous_of_discreteTopology x) =
      p ^ j • x := by
  rw [← AddMonoidHom.comp_apply, ← explicitCoeff2_comp]
  exact explicitCoeff2_eq_nsmul G _ _ _ (mulPow_reduce χ h) x

end DegreeTwo

end ZModTwist

/-! ### The bottom level $`I(\chi)/p` of a pro-$`p` group -/

section LevelOne

variable (hG : IsProP p G)
include hG

-- Not `@[simp]`: the simp lemma `charScalar_apply` rewrites the left-hand side to
-- `PadicInt.toZModPow 1 (χ g)` first, so the tagged lemma fails the `simpNF` linter.
/-- *A pro-{lean}`p` group acts trivially on $`I(\chi)/p`*: the scalar $`\chi(g) \bmod p` is $`1`,
because a continuous character of a pro-{lean}`p` group takes values in the principal units
$`1 + p\mathbb{Z}_p`. -/
theorem IsProP.charScalar_one_eq_one (g : G) : charScalar χ 1 g = 1 := by
  rw [charScalar_apply]
  exact mem_unitsPrincipal_iff_toZModPow.mp (hG.mem_unitsPrincipal_one χ g)

/-- The action of a pro-{lean}`p` group on the bottom level $`I(\chi)/p` of the twisted coefficients
is trivial. -/
@[simp]
theorem IsProP.smul_zModTwist_one_eq_self (g : G) (x : ZModTwist χ 1) : g • x = x :=
  ZModTwist.ext (by rw [ZModTwist.val_smul, hG.charScalar_one_eq_one χ g, one_mul])

end LevelOne

end TauCeti
