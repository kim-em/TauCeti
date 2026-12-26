/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Category.TopPair
public import Mathlib.Topology.Homotopy.Contractible
public import TauCeti.Topology.PathSpace.Moore.Between.Basic
public import TauCeti.Topology.PathSpace.Moore.Truncate
import scripts.DocRoles

set_option doc.verso true

/-!
# Moore paths from a basepoint

For a point $`b` of a space $`X`, the *based path space* $`P_b X` =
{forward_lean (ns := TauCeti)}`MoorePathFrom X b` is the space of Moore paths starting at $`b`, with
the subspace topology of all Moore paths. Its end point is free. The Moore loops at $`b` act on it
from the left by concatenation in front; the action is continuous, strictly associative and strictly
unital, because Moore concatenation is.

The based path space is contractible: truncating a path $`\gamma` at the time
$`t \cdot \operatorname{length}(\gamma)` deforms the constant path of length zero at $`b` (at
$`t = 0`) into $`\gamma` (at $`t = 1`), continuously in $`\gamma` and $`t`
({forward}`TauCeti.MoorePathFrom.truncateHomotopy`). The contraction fixes the constant path, but it
does not commute with the loop action: truncating $`\omega \cdot \gamma` early truncates inside the
loop $`\omega`.

These are the two inputs for the cubical chains of $`P_b X`: a left module over the chains of the
Moore loops at $`b` with the homology of a point, the module against which free resolutions over
the chains of the loop space are compared in Brown's theory of twisted tensor products.

## Main definitions

* {forward}`TauCeti.MoorePathFrom` of $`X` and $`b`: the Moore paths starting at $`b`.
* {forward}`TauCeti.MoorePathFrom.refl` of $`X` and $`b`: the constant path of length zero at $`b`.
* {forward}`TauCeti.MoorePathFrom.leftAct`: concatenation of a Moore loop at $`b` in front of a
  path.
* {forward}`TauCeti.MoorePathFrom.endpoint` of $`X` and $`b`: the end point, which the left loop
  action preserves.
* {forward}`TauCeti.MoorePathFrom.truncateHomotopy`: the homotopy from the constant map at the
  constant path to the identity, by truncation.
* {forward}`TauCeti.MoorePathBetween.toMoorePathFrom`: a Moore path from $`b` to $`c` as a path from
  $`b`. It is an equivariant embedding onto the paths ending at $`c`, the fibre of the end point map
  over $`c`.
* {forward}`TauCeti.MoorePathBetween.transFrom` of $`a` and $`b`: concatenation
  $`P_{a\to b} X \times P_b X \to P_a X` of a path from $`a` to $`b` with a path starting at $`b`,
  balanced over the loops at $`b` and commuting with the loops at $`a` acting in front.
* {forward}`TauCeti.MooreLoopSpace.toMoorePathFrom`: a Moore loop at $`b` as a Moore path from $`b`,
  an embedding ({forward}`TauCeti.MooreLoopSpace.isEmbedding_toMoorePathFrom`) which turns the
  product of loops into the left action ({forward}`TauCeti.MooreLoopSpace.toMoorePathFrom_mul`).
* {forward}`TauCeti.MoorePathFrom.loopPair` of $`X` and $`b`: the pair $`(P_b X, \Omega_b X)` of the
  based path space and the Moore loops, included by
  {forward}`TauCeti.MooreLoopSpace.toMoorePathFrom`.

## Main results

* The {name}`MulAction` and {name}`ContinuousSMul` instances of the Moore loops at $`b` on $`P_b X`.
* The {name}`ContractibleSpace` instance on $`P_b X`.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, §7.1.
* E. H. Brown, _Twisted tensor products, I_, Ann. of Math. (2) 69 (1959), 223–246.
-/

public noncomputable section

open scoped unitInterval

namespace TauCeti

/-- The *based path space* $`P_b X`: the Moore paths starting at {lean}`b`, with the subspace
topology of all Moore paths. -/
abbrev MoorePathFrom (X : Type*) [TopologicalSpace X] (b : X) :=
  {γ : MoorePath X // γ.source = b}

namespace MoorePathFrom

variable {X : Type*} [TopologicalSpace X] {b : X}

/-- The underlying Moore path. -/
def toMoorePath (γ : MoorePathFrom X b) : MoorePath X := γ.val

@[simp]
theorem toMoorePath_mk (γ : MoorePath X) (h : γ.source = b) :
    toMoorePath (b := b) ⟨γ, h⟩ = γ := (rfl)

/-- {name}`toMoorePath` is the coercion to the underlying subtype value. This is for rewriting
through maps of subtypes, such as {name}`Homeomorph.subtype`, whose simp lemmas are stated with the
coercion. -/
theorem toMoorePath_eq_coe (γ : MoorePathFrom X b) : γ.toMoorePath = (γ : MoorePath X) := (rfl)

@[ext]
theorem ext {γ δ : MoorePathFrom X b} (h : γ.toMoorePath = δ.toMoorePath) : γ = δ :=
  Subtype.ext h

@[simp]
theorem source (γ : MoorePathFrom X b) : γ.toMoorePath.source = b := γ.property

@[fun_prop]
theorem continuous_toMoorePath : Continuous (toMoorePath : MoorePathFrom X b → MoorePath X) :=
  continuous_subtypeVal

variable (X b) in
/-- The constant path of length zero at {lean}`b`, the basepoint of $`P_b X`. -/
def refl : MoorePathFrom X b :=
  ⟨MoorePath.refl b, MoorePath.source_refl b⟩

@[simp]
theorem toMoorePath_refl : (refl X b).toMoorePath = MoorePath.refl b := (rfl)

/-! ### The left action of Moore loops -/

/-- Concatenate a Moore loop at {lean}`b` in front of a Moore path starting at {lean}`b`. -/
def leftAct (ω : MooreLoopSpace X b) (γ : MoorePathFrom X b) : MoorePathFrom X b :=
  ⟨ω.toMoorePath.trans γ.toMoorePath (by simp), by simp⟩

@[simp]
theorem toMoorePath_leftAct (ω : MooreLoopSpace X b) (γ : MoorePathFrom X b) :
    (leftAct ω γ).toMoorePath = ω.toMoorePath.trans γ.toMoorePath (by simp) :=
  (rfl)

@[simp]
theorem leftAct_one (γ : MoorePathFrom X b) : leftAct 1 γ = γ :=
  ext (by simp)

@[simp]
theorem leftAct_mul (ω ω' : MooreLoopSpace X b) (γ : MoorePathFrom X b) :
    leftAct (ω * ω') γ = leftAct ω (leftAct ω' γ) :=
  ext (by simp [MoorePath.trans_assoc])

/-- The left loop action is jointly continuous. -/
theorem continuous_leftAct :
    Continuous fun p : MooreLoopSpace X b × MoorePathFrom X b ↦ leftAct p.1 p.2 :=
  ((MooreLoopSpace.continuous_toMoorePath.comp continuous_fst).moorePath_trans
    (continuous_toMoorePath.comp continuous_snd) _).subtype_mk _

/-- The action of the Moore loops at {lean}`b` on the paths from {lean}`b`, by concatenation in
front. -/
instance : MulAction (MooreLoopSpace X b) (MoorePathFrom X b) where
  smul := leftAct
  one_smul := leftAct_one
  mul_smul := leftAct_mul

@[simp]
theorem smul_eq_leftAct (ω : MooreLoopSpace X b) (γ : MoorePathFrom X b) :
    ω • γ = leftAct ω γ := rfl

instance : ContinuousSMul (MooreLoopSpace X b) (MoorePathFrom X b) :=
  ⟨continuous_leftAct⟩

/-! ### The end point -/

variable (X b) in
/-- The *end point* of a Moore path from {lean}`b`, the projection of the path fibration
$`P_b X \to X`. -/
def endpoint : C(MoorePathFrom X b, X) :=
  ⟨fun γ ↦ γ.toMoorePath.target, MoorePath.continuous_target.comp continuous_toMoorePath⟩

theorem endpoint_apply (γ : MoorePathFrom X b) : endpoint X b γ = γ.toMoorePath.target :=
  (rfl)

/-- The constant path of length zero at {lean}`b` ends at {lean}`b`. -/
@[simp]
theorem endpoint_refl : endpoint X b (refl X b) = b := by
  rw [endpoint_apply, toMoorePath_refl, MoorePath.target_refl]

/-- Concatenating a loop in front does not move the end point. -/
@[simp]
theorem endpoint_leftAct (ω : MooreLoopSpace X b) (γ : MoorePathFrom X b) :
    endpoint X b (leftAct ω γ) = endpoint X b γ := by
  simp [endpoint_apply]

/-! ### The contraction -/

/-- The *contraction of the based path space* by truncation: at time $`t` a path $`\gamma` is
truncated at $`t \cdot \operatorname{length}(\gamma)`. It is a homotopy from the constant map at the
constant path of length zero to the identity. -/
def truncateHomotopy :
    (ContinuousMap.const (MoorePathFrom X b) (refl X b)).Homotopy
      (ContinuousMap.id (MoorePathFrom X b)) where
  toFun p := ⟨p.2.toMoorePath.truncate (unitInterval.toNNReal p.1 * p.2.toMoorePath.length),
    by rw [MoorePath.source_truncate, source]⟩
  continuous_toFun := by fun_prop
  map_zero_left γ := ext (by simp)
  map_one_left γ := ext (by simp)

@[simp]
theorem toMoorePath_truncateHomotopy (t : I) (γ : MoorePathFrom X b) :
    (truncateHomotopy (t, γ)).toMoorePath =
      γ.toMoorePath.truncate (unitInterval.toNNReal t * γ.toMoorePath.length) :=
  (rfl)

/-- The contraction fixes the constant path of length zero at every time. -/
@[simp]
theorem truncateHomotopy_refl (t : I) : truncateHomotopy (t, refl X b) = refl X b :=
  ext (by simp)

/-- *The based path space is contractible.* -/
instance : ContractibleSpace (MoorePathFrom X b) :=
  (contractible_iff_id_nullhomotopic _).2 ⟨refl X b, ⟨truncateHomotopy.symm⟩⟩

/-- The end point of a Moore path from {lean}`b` lies in the path component of {lean}`b`: the based
path space is path connected, and the end point of the constant path is {lean}`b`. -/
theorem endpoint_mem_pathComponent (γ : MoorePathFrom X b) : endpoint X b γ ∈ pathComponent b := by
  simpa [endpoint_apply, mem_pathComponent_iff] using
    (PathConnectedSpace.joined (refl X b) γ).map (endpoint X b).continuous

end MoorePathFrom

/-! ### The fibres of the end point map -/

namespace MoorePathBetween

variable {X : Type*} [TopologicalSpace X] {b c : X}

variable (b c) in
/-- A Moore path from {lean}`b` to {lean}`c`, read as a Moore path from {lean}`b`: the inclusion of
the fibre over {lean}`c` of the end point map $`P_b X \to X`. -/
def toMoorePathFrom : C(MoorePathBetween X b c, MoorePathFrom X b) :=
  ⟨fun γ ↦ ⟨γ.toMoorePath, γ.source⟩, continuous_toMoorePath.subtype_mk _⟩

@[simp]
theorem toMoorePath_toMoorePathFrom (γ : MoorePathBetween X b c) :
    (toMoorePathFrom b c γ).toMoorePath = γ.toMoorePath :=
  (rfl)

/-- A Moore path from {lean}`b` to {lean}`c` ends at {lean}`c`. -/
@[simp]
theorem endpoint_toMoorePathFrom (γ : MoorePathBetween X b c) :
    MoorePathFrom.endpoint X b (toMoorePathFrom b c γ) = c :=
  γ.target

/-- The inclusion commutes with the concatenation of loops at {lean}`b` in front. -/
theorem toMoorePathFrom_smul (ω : MooreLoopSpace X b) (γ : MoorePathBetween X b c) :
    toMoorePathFrom b c (ω • γ) = ω • toMoorePathFrom b c γ :=
  MoorePathFrom.ext (by simp)

/-- The inclusion commutes with the concatenation of loops at {lean}`b` in front, in the form of the
{name}`leftAct` functions. -/
@[simp]
theorem toMoorePathFrom_leftAct (ω : MooreLoopSpace X b) (γ : MoorePathBetween X b c) :
    toMoorePathFrom b c (leftAct ω γ) = MoorePathFrom.leftAct ω (toMoorePathFrom b c γ) :=
  MoorePathFrom.ext (by simp)

/-- The paths from {lean}`b` to {lean}`c` are the paths from {lean}`b` ending at {lean}`c`. -/
theorem range_toMoorePathFrom :
    Set.range (toMoorePathFrom b c) = MoorePathFrom.endpoint X b ⁻¹' {c} := by
  refine Set.Subset.antisymm (Set.range_subset_iff.2 fun γ ↦ endpoint_toMoorePathFrom γ)
    fun γ hγ ↦ ⟨⟨γ.toMoorePath, γ.source, hγ⟩, MoorePathFrom.ext (by simp)⟩

/-- The paths from {lean}`b` to {lean}`c` carry the topology induced from the paths from {lean}`b`.
-/
theorem isEmbedding_toMoorePathFrom : Topology.IsEmbedding (toMoorePathFrom b c) := by
  -- Both are subspaces of the Moore paths, and the inclusion commutes with the two inclusions.
  have h : (Subtype.val ∘ toMoorePathFrom b c : MoorePathBetween X b c → MoorePath X) =
      Subtype.val :=
    funext fun ⟨γ, hγ⟩ ↦ toMoorePath_mk γ hγ
  exact (Topology.IsEmbedding.subtypeVal.of_comp_iff).1 (h ▸ Topology.IsEmbedding.subtypeVal)

/-! ### Concatenating a path with a path from its end point -/

/-- *Concatenation* $`P_{a\to b} X \times P_b X \to P_a X` of a Moore path from {lean}`a` to
{lean}`b` with a Moore path starting at {lean}`b`. -/
def transFrom (a b : X) : C(MoorePathBetween X a b × MoorePathFrom X b, MoorePathFrom X a) where
  toFun p := ⟨p.1.toMoorePath.trans p.2.toMoorePath (p.1.target.trans p.2.source.symm),
    (MoorePath.source_trans _ _ _).trans p.1.source⟩
  continuous_toFun := ((continuous_toMoorePath.comp continuous_fst).moorePath_trans
    (MoorePathFrom.continuous_toMoorePath.comp continuous_snd)
      fun p ↦ p.1.target.trans p.2.source.symm).subtype_mk _

@[simp]
theorem toMoorePath_transFrom {a : X} (p : MoorePathBetween X a b × MoorePathFrom X b) :
    (transFrom a b p).toMoorePath = p.1.toMoorePath.trans p.2.toMoorePath (by simp) :=
  MoorePathFrom.toMoorePath_mk _ _

/-- Concatenation is balanced over the loops at {lean}`b`:
$`(\gamma \star \omega) \star \delta = \gamma \star (\omega \star \delta)`. -/
theorem transFrom_op_smul {a : X} (ω : MooreLoopSpace X b) (γ : MoorePathBetween X a b)
    (δ : MoorePathFrom X b) : transFrom a b (MulOpposite.op ω • γ, δ) = transFrom a b (γ, ω • δ) :=
  MoorePathFrom.ext (by simp [MoorePath.trans_assoc])

/-- Concatenation commutes with the loops at {lean}`a` acting in front:
$`(\omega \star \gamma) \star \delta = \omega \star (\gamma \star \delta)`.
-/
theorem transFrom_smul {a : X} (ω : MooreLoopSpace X a) (γ : MoorePathBetween X a b)
    (δ : MoorePathFrom X b) : transFrom a b (ω • γ, δ) = ω • transFrom a b (γ, δ) :=
  MoorePathFrom.ext (by simp [MoorePath.trans_assoc])

end MoorePathBetween

/-! ### Loops as paths -/

namespace MooreLoopSpace

variable {X : Type*} [TopologicalSpace X] {b : X}

/-- A Moore loop at {lean}`b`, read as a Moore path starting at {lean}`b`. -/
def toMoorePathFrom : C(MooreLoopSpace X b, MoorePathFrom X b) :=
  ⟨fun ω ↦ ⟨ω.toMoorePath, ω.source_eq⟩, continuous_toMoorePath.subtype_mk _⟩

@[simp]
theorem toMoorePath_toMoorePathFrom (ω : MooreLoopSpace X b) :
    (toMoorePathFrom ω).toMoorePath = ω.toMoorePath :=
  MoorePathFrom.toMoorePath_mk _ _

/-- A loop read as a path ends at the base point. -/
@[simp]
theorem endpoint_toMoorePathFrom (ω : MooreLoopSpace X b) :
    MoorePathFrom.endpoint X b (toMoorePathFrom ω) = b := by
  rw [MoorePathFrom.endpoint_apply, toMoorePath_toMoorePathFrom, ω.target_eq]

/-- The loops at {lean}`b`, read as paths, are the paths from {lean}`b` ending at {lean}`b`. -/
theorem range_toMoorePathFrom :
    Set.range (toMoorePathFrom : MooreLoopSpace X b → MoorePathFrom X b) =
      MoorePathFrom.endpoint X b ⁻¹' {b} := by
  ext γ
  refine ⟨?_, fun hγ ↦ ⟨⟨γ.toMoorePath, γ.source, hγ⟩, MoorePathFrom.ext ?_⟩⟩
  · rintro ⟨ω, rfl⟩
    exact endpoint_toMoorePathFrom ω
  · exact toMoorePath_toMoorePathFrom _

/-- Reading loops as paths is an embedding. -/
theorem isEmbedding_toMoorePathFrom :
    Topology.IsEmbedding (toMoorePathFrom : MooreLoopSpace X b → MoorePathFrom X b) :=
  Topology.IsEmbedding.of_comp toMoorePathFrom.continuous MoorePathFrom.continuous_toMoorePath
    (by convert isEmbedding_toMoorePath (X := X) (x := b) using 1
        funext ω
        exact toMoorePath_toMoorePathFrom ω)

/-- Reading loops as paths turns the product of loops into the left action of loops on paths. -/
@[simp]
theorem toMoorePathFrom_mul (ω ω' : MooreLoopSpace X b) :
    toMoorePathFrom (ω * ω') = ω • toMoorePathFrom ω' :=
  MoorePathFrom.ext (by simp [toMoorePath_mul])

/-- Reading loops as paths is the orbit map
{lean}`fun ω : MooreLoopSpace X b => ω • MoorePathFrom.refl X b` of the constant path. -/
theorem toMoorePathFrom_eq_smul_refl (ω : MooreLoopSpace X b) :
    toMoorePathFrom ω = ω • MoorePathFrom.refl X b :=
  MoorePathFrom.ext (by simp)

end MooreLoopSpace

namespace MoorePathFrom

variable (X : Type*) [TopologicalSpace X] (b : X)

/-- The pair $`(P_b X, \Omega_b X)` of the Moore paths from {lean}`b` and the Moore loops at
{lean}`b`, the loops included as the paths ending at {lean}`b`
({name}`TauCeti.MooreLoopSpace.toMoorePathFrom`). -/
abbrev loopPair : TopPair :=
  TopPair.of (TopCat.ofHom (MooreLoopSpace.toMoorePathFrom (X := X) (b := b)))
    MooreLoopSpace.isEmbedding_toMoorePathFrom

/-- The ambient space of {name}`TauCeti.MoorePathFrom.loopPair`, the based path space, is
contractible. -/
instance : ContractibleSpace (loopPair X b).fst :=
  inferInstanceAs (ContractibleSpace (MoorePathFrom X b))

end MoorePathFrom

end TauCeti
