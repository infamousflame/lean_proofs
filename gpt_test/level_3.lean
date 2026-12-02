import Mathlib

namespace BGS

/-- Binary words, languages, and oracles. -/
abbrev Word   := List Bool
abbrev Lang   := Language Bool
abbrev Oracle := Language Bool

/-
We use three stacks:
  0,1 : ordinary work/input stacks
  2   : query stack.

Two stacks already give a standard Turing-complete machine model;
the third is reserved for oracle queries.
-/

inductive StackOp
  | stay
  | pop
  | push (b : Bool)
  deriving DecidableEq, Fintype

def StackOp.run : StackOp → List Bool → List Bool
  | .stay, s      => s
  | .pop, []      => []
  | .pop, _ :: s  => s
  | .push b, s    => b :: s

abbrev View := Fin 3 → Option Bool

structure Action (q : Nat) where
  next : Fin q
  op   : Fin 3 → StackOp
  deriving DecidableEq

/--
A finite-control nondeterministic 3-stack query machine.

`delta` is extensionally a finite transition table:
both its domain and the type of possible actions are finite.
Hence it cannot contain an arbitrary language as hidden advice.
-/
structure QueryMachine where
  states : Nat

  start  : Fin states
  accept : Fin states
  reject : Fin states

  query  : Fin states
  yes    : Fin states
  no     : Fin states

  delta :
    Fin states →
    View →
    Finset (Action states)

structure Config (M : QueryMachine) where
  state  : Fin M.states
  stacks : Fin 3 → List Bool
  deriving DecidableEq

def initialConfig (M : QueryMachine) (x : Word) : Config M :=
  {
    state := M.start
    stacks := fun i =>
      if i = (0 : Fin 3) then x else []
  }

def localView {M : QueryMachine} (c : Config M) : View :=
  fun i => (c.stacks i).head?

def applyAction
    (M : QueryMachine)
    (a : Action M.states)
    (c : Config M) : Config M :=
  {
    state := a.next
    stacks := fun i => (a.op i).run (c.stacks i)
  }

/--
One machine step.

An oracle query itself is one step.  The query is the complete contents
of stack 2.  Because at most one symbol can be pushed per ordinary step,
a t-step computation cannot generate a query longer than t.
-/
inductive Step (M : QueryMachine) (A : Oracle) :
    Config M → Config M → Prop

  | oracleYes (c : Config M)
      (hq : c.state = M.query)
      (hA : c.stacks (2 : Fin 3) ∈ A) :
      Step M A c { c with state := M.yes }

  | oracleNo (c : Config M)
      (hq : c.state = M.query)
      (hA : c.stacks (2 : Fin 3) ∉ A) :
      Step M A c { c with state := M.no }

  | ordinary (c : Config M)
      (hquery : c.state ≠ M.query)
      (haccept : c.state ≠ M.accept)
      (hreject : c.state ≠ M.reject)
      (a : Action M.states)
      (ha : a ∈ M.delta c.state (localView c)) :
      Step M A c (applyAction M a c)

/-- Reachability in exactly `n` steps. -/
inductive ReachesIn (M : QueryMachine) (A : Oracle) :
    Nat → Config M → Config M → Prop

  | zero (c : Config M) :
      ReachesIn M A 0 c c

  | succ {n : Nat} {c d e : Config M}
      (h₁ : Step M A c d)
      (h₂ : ReachesIn M A n d e) :
      ReachesIn M A (n + 1) c e

def AcceptsWithin
    (M : QueryMachine)
    (A : Oracle)
    (x : Word)
    (t : Nat) : Prop :=
  ∃ k ≤ t, ∃ c : Config M,
    ReachesIn M A k (initialConfig M x) c ∧
    c.state = M.accept

def RejectsWithin
    (M : QueryMachine)
    (A : Oracle)
    (x : Word)
    (t : Nat) : Prop :=
  ∃ k ≤ t, ∃ c : Config M,
    ReachesIn M A k (initialConfig M x) c ∧
    c.state = M.reject

/-- The ordinary transition relation has at most one successor. -/
def QueryMachine.Deterministic (M : QueryMachine) : Prop :=
  ∀ q v, (M.delta q v).card ≤ 1

abbrev DQueryMachine :=
  { M : QueryMachine // M.Deterministic }

/--
A convenient elementary definition of "polynomially bounded".

Using `c * (n+1)^k` avoids making the formalization depend on the exact
Mathlib API for natural-coefficient polynomials.
-/
def PolyBound (t : Nat → Nat) : Prop :=
  ∃ c k : Nat, ∀ n : Nat,
    t n ≤ c * (n + 1) ^ k

def DecidesWithin
    (M : DQueryMachine)
    (A : Oracle)
    (L : Lang)
    (t : Nat → Nat) : Prop :=
  ∀ x : Word,
    (x ∈ L ↔ AcceptsWithin M.1 A x (t x.length)) ∧
    (x ∉ L ↔ RejectsWithin M.1 A x (t x.length))

/-
For NP we use an external clock:
a branch that has not accepted within `t |x|` steps is killed/rejected.
This is equivalent to the usual polynomial-time definition.
-/
def RecognizesWithin
    (M : QueryMachine)
    (A : Oracle)
    (L : Lang)
    (t : Nat → Nat) : Prop :=
  ∀ x : Word,
    (x ∈ L ↔ AcceptsWithin M A x (t x.length))

def RelP (A : Oracle) : Set Lang :=
  { L |
      ∃ M : DQueryMachine,
      ∃ t : Nat → Nat,
        PolyBound t ∧ DecidesWithin M A L t }

def RelNP (A : Oracle) : Set Lang :=
  { L |
      ∃ M : QueryMachine,
      ∃ t : Nat → Nat,
        PolyBound t ∧ RecognizesWithin M A L t }

/-- Deterministic polynomial time is contained in nondeterministic
    polynomial time relative to every oracle. -/
theorem relP_subset_relNP (A : Oracle) :
    RelP A ⊆ RelNP A := by
  rintro L ⟨M, t, ht, hdec⟩
  refine ⟨M.1, t, ht, ?_⟩
  intro x
  exact (hdec x).1

/-- Unary language used in the separation construction. -/
def IsZeroWord (x : Word) : Prop :=
  ∀ b ∈ x, b = false

def UnaryWitness (B : Oracle) : Lang :=
  { x |
      IsZeroWord x ∧
      ∃ y : Word, y.length = x.length ∧ y ∈ B }

/-
SORRY 1.

Construct the small nondeterministic query machine which, on 0^n,
guesses n bits, puts them on the query stack, queries B, and accepts
exactly when B answers yes.

To fill this:
  * explicitly define the finite transition table;
  * prove the invariant relating the input length to the guessed word;
  * give a linear polynomial time bound.
-/
theorem unaryWitness_mem_relNP (B : Oracle) :
    UnaryWitness B ∈ RelNP B := by
  sorry

/--
The BGS normal-form polynomial clock.
-/
def clock (i n : Nat) : Nat :=
  i + n ^ i

/--
An enumeration with arbitrary repetitions so that every polynomial-time
machine occurs at some index whose normal-form clock dominates its
given polynomial time bound.
-/
def IsClockingEnumeration
    (e : Nat → DQueryMachine) : Prop :=
  ∀ (M : DQueryMachine) (t : Nat → Nat),
    PolyBound t →
    ∃ i : Nat,
      e i = M ∧
      ∀ n : Nat, t n ≤ clock i n

/-
SORRY 2.

Encode finite-state stack machines by natural numbers and enumerate
them with sufficiently much repetition/padding.

Required ingredients:
  * an explicit encoding/decoding of `QueryMachine`;
  * countability/enumerability of finite transition tables;
  * a padding argument showing that for every polynomially bounded `t`
    one may choose an occurrence i with
        t n ≤ i + n^i
    for every n.
-/
theorem exists_clocking_enumeration :
    ∃ e : Nat → DQueryMachine, IsClockingEnumeration e := by
  sorry

/-
SORRY 3: the main diagonal construction.

Given a clocking enumeration e:

Stage i:
  * choose m_i beyond the previous protection threshold with
        clock i m_i < 2^m_i;
  * simulate e i on 0^m_i using the finite oracle built so far;
  * if it accepts, add no m_i-bit word;
  * otherwise add an m_i-bit word not queried in the bounded run;
  * protect every string of length ≤ 2^m_i from later changes.

The proof obligations are:
  1. exponential eventually dominates `clock i`;
  2. fewer than 2^m_i queries are made;
  3. an unqueried m_i-bit word therefore exists;
  4. later stages cannot change any oracle answer in the simulated run;
  5. every P^B decider is hit at an occurrence whose clock dominates
     its actual polynomial bound.
-/
theorem diagonal_oracle
    (e : Nat → DQueryMachine)
    (he : IsClockingEnumeration e) :
    ∃ B : Oracle, UnaryWitness B ∉ RelP B := by
  sorry

theorem exists_separating_oracle :
    ∃ B : Oracle, RelP B ≠ RelNP B := by
  rcases exists_clocking_enumeration with ⟨e, he⟩
  rcases diagonal_oracle e he with ⟨B, hnotP⟩
  refine ⟨B, ?_⟩
  intro hEq
  apply hnotP
  rw [hEq]
  exact unaryWitness_mem_relNP B

/-
SORRY 4: collapsing oracle.

The clean mathematical route used above is:

  choose a PSPACE-complete A;
  prove PSPACE ⊆ P^A;
  prove NP^A ⊆ NPSPACE;
  formalize Savitch's theorem NPSPACE = PSPACE.

Mathlib currently does not supply that whole space-complexity layer.

An alternative closer to Baker-Gill-Solovay is to formalize their
self-referential oracle A = K(A), which avoids formalizing PSPACE but
requires a universal encoding of the query machines and an induction
on query length.
-/
theorem exists_collapsing_oracle :
    ∃ A : Oracle, RelP A = RelNP A := by
  sorry

/--
Baker--Gill--Solovay relativization theorem.
No `sorry` remains here once the four substantive lemmas above are
formalized.
-/
theorem baker_gill_solovay :
    ∃ A B : Oracle,
      RelP A = RelNP A ∧
      RelP B ≠ RelNP B := by
  rcases exists_collapsing_oracle with ⟨A, hA⟩
  rcases exists_separating_oracle with ⟨B, hB⟩
  exact ⟨A, B, hA, hB⟩

end BGS
