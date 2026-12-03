import Mathlib
import Cslib

/-!
Baker--Gill--Solovay.

This file is a formalisation blueprint.  It is NOT compile-verified.
For a current full development I would port/use the `evalOracle`,
`PWithOracle`, and `NPWithOracle` definitions documented in CSLibExt.
-/

noncomputable section

namespace BakerGillSolovay

abbrev Word := List Bool
abbrev Oracle := Word → Bool
abbrev DecisionProblem := Word → Bool
abbrev DecisionClass := Set DecisionProblem

abbrev History := List (Word × Bool)

/--
Self-delimiting framing of a bitstring.

Each source bit `b` becomes `true,b`, and `false` terminates the frame.
Thus concatenated frames can be parsed uniquely.
-/
def frame (x : Word) : Word :=
  x.flatMap (fun b => [true, b]) ++ [false]

/-- Encoding of a pair of bitstrings. -/
def encodePair (x y : Word) : Word :=
  frame x ++ frame y

/--
The adaptive oracle evaluator used for relativized polynomial time.

`fuel` bounds the number of oracle queries and `cap` bounds their length.
-/
def evalOracle {α β : Type*}
    (cap : ℕ)
    (nextQ : Word × List (Word × α) → Word)
    (final : Word × List (Word × α) → β)
    (oracle : Word → α)
    (x : Word)
    (fuel : ℕ)
    (hist : List (Word × α)) : β :=
  match fuel with
  | 0 => final (x, hist)
  | fuel + 1 =>
      let q := nextQ (x, hist)
      if q.length ≤ cap then
        evalOracle cap nextQ final oracle x fuel
          (hist ++ [(q, oracle q)])
      else
        final (x, hist)

/-
At this point a faithful implementation should use Mathlib's

  Turing.TM2ComputableInPolyTime

(or the corresponding CSLib multi-tape resource predicate) to define
"nextQ" and "final" being polynomial-time computable.

In particular, it must NOT use an arbitrary Lean function without a
machine certificate.

A typical definition is of the following shape:

def IsPolyTime {α β}
    (encα : α → List Bool)
    (encβ : β → List Bool)
    (f : α → β) : Prop :=
  ∃ c : Turing.TM2ComputableInPolyTime encα encβ f,
    ∀ k, Finite (c.tm.Γ k)

The final conjunct prevents an infinite internal alphabet from hiding
unbounded computation in one transition.

The concrete self-delimiting encodings for histories and pairs still
have to be wired into this definition.
-/

/--
The intended `P^O`.

This is the definition supplied by the current CSLib extension layer:
polynomially many adaptive, polynomial-length oracle queries, with
polynomial-time `nextQ` and `final`.
-/
-- def PWithOracle (O : Oracle) : DecisionClass :=
--   {L | ∃ queryCount queryLength : Polynomial ℕ,
--     ∃ nextQ : Word × History → Word,
--     ∃ final : Word × History → Bool,
--       IsPolyTime nextQ ∧
--       IsPolyTime final ∧
--       ∀ x,
--         (L x = true ↔
--           evalOracle (queryLength.eval x.length)
--             nextQ final O x
--             (queryCount.eval x.length) [] = true)}

/--
The intended `NP^O`: the same computation, preceded by an existential
polynomial-length witness.
-/
-- def NPWithOracle (O : Oracle) : DecisionClass :=
--   {L | ∃ witnessBound queryCount queryLength : Polynomial ℕ,
--     ∃ nextQ : Word × History → Word,
--     ∃ final : Word × History → Bool,
--       IsPolyTime nextQ ∧
--       IsPolyTime final ∧
--       ∀ x,
--         (L x = true ↔
--           ∃ w : Word,
--             w.length ≤ witnessBound.eval x.length ∧
--             evalOracle (queryLength.eval x.length)
--               nextQ final O (encodePair x w)
--               (queryCount.eval x.length) [] = true)}

/-
Once the definitions above have been connected to the CSLib/Mathlib
machine certificates, this is the exact target.
-/

-- theorem exists_collapsing_oracle :
--     ∃ A : Oracle, PWithOracle A = NPWithOracle A := by
--   sorry

-- theorem exists_separating_oracle :
--     ∃ B : Oracle, PWithOracle B ≠ NPWithOracle B := by
--   sorry

-- theorem baker_gill_solovay :
--     ∃ A B : Oracle,
--       PWithOracle A = NPWithOracle A ∧
--       PWithOracle B ≠ NPWithOracle B := by
--   obtain ⟨A, hA⟩ := exists_collapsing_oracle
--   obtain ⟨B, hB⟩ := exists_separating_oracle
--   exact ⟨A, B, hA, hB⟩

end BakerGillSolovay
