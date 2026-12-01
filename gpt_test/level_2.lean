import Mathlib

namespace Savitch

abbrev Language := Set (List Bool)
abbrev SpaceBound := ℕ → ℕ

inductive Dir | left | stay | right

def Dir.move : Dir → ℕ → ℕ
  | .left, n => n - 1
  | .stay, n => n
  | .right, n => n + 1

/-- Nondeterministic TM: read-only input, one work tape.
`delta q (input symbol, `none` if off the end) (work symbol)` is the set of
`(new state, symbol written, input-head move, work-head move)`. -/
structure NTM where
  State : Type
  stateFinite : Finite State
  WorkSym : Type
  workSymFinite : Finite WorkSym
  startState : State
  acceptState : State
  blank : WorkSym
  delta : State → Option Bool → WorkSym →
    Set (State × WorkSym × Dir × Dir)

attribute [instance] NTM.stateFinite NTM.workSymFinite

def NTM.Deterministic (M : NTM) : Prop :=
  ∀ q a b, (M.delta q a b).Subsingleton

structure Config (M : NTM) where
  state : M.State
  inputHead : ℕ
  work : List M.WorkSym
  workHead : ℕ

/-- Write `a` at cell `i`, padding with blanks if needed. -/
def writeCell {γ : Type} (blank : γ) (l : List γ) (i : ℕ) (a : γ) : List γ :=
  (l ++ List.replicate (i + 1 - l.length) blank).set i a

def Step (M : NTM) (x : List Bool) (c d : Config M) : Prop :=
  ∃ q' a dI dW,
    (q', a, dI, dW) ∈
        M.delta c.state x[c.inputHead]? (c.work.getD c.workHead M.blank) ∧
    d = { state := q'
          inputHead := dI.move c.inputHead
          work := writeCell M.blank c.work c.workHead a
          workHead := dW.move c.workHead }

def initialConfig (M : NTM) (x : List Bool) : Config M :=
  { state := M.startState, inputHead := 0, work := [], workHead := 0 }

def Accepting (M : NTM) (c : Config M) : Prop :=
  c.state = M.acceptState

def Reaches (M : NTM) (x : List Bool) : Config M → Config M → Prop :=
  Relation.ReflTransGen (Step M x)

def NAccepts (M : NTM) (x : List Bool) : Prop :=
  ∃ c : Config M, Reaches M x (initialConfig M x) c ∧ Accepting M c

def configSpace {M : NTM} (c : Config M) : ℕ := c.work.length

def RunsInSpace (M : NTM) (s : SpaceBound) : Prop :=
  ∀ (x : List Bool) (c : Config M),
    Reaches M x (initialConfig M x) c → configSpace c ≤ s x.length

def InNSPACEExact (s : SpaceBound) (L : Language) : Prop :=
  ∃ M : NTM, RunsInSpace M s ∧ ∀ x, x ∈ L ↔ NAccepts M x

/-! ## Graph-theoretic core -/

def BoundedReach {α : Type} (edge : α → α → Prop) : ℕ → α → α → Prop
  | 0, u, v => u = v ∨ edge u v
  | k + 1, u, v => ∃ m, BoundedReach edge k u m ∧ BoundedReach edge k m v

theorem boundedReach_refl {α : Type} (edge : α → α → Prop) (k : ℕ) (u : α) :
    BoundedReach edge k u u := by
  induction k with
  | zero => exact Or.inl rfl
  | succ k ih => exact ⟨u, ih, ih⟩

theorem boundedReach_succ {α : Type} (edge : α → α → Prop) {k : ℕ} {u v : α}
    (h : BoundedReach edge k u v) : BoundedReach edge (k + 1) u v :=
  ⟨u, boundedReach_refl edge k u, h⟩

theorem boundedReach_mono
    {α : Type}
    (edge : α → α → Prop)
    {u v : α} :
    ∀ {i j : ℕ}, i ≤ j →
      BoundedReach edge i u v →
      BoundedReach edge j u v := by
  intro i j hij H
  induction hij with
  | refl => exact H
  | step _ ih => exact boundedReach_succ edge ih

/-- Walks of exactly `n` edges. -/
inductive EdgeWalk {α : Type} (edge : α → α → Prop) : ℕ → α → α → Prop
  | nil (u : α) : EdgeWalk edge 0 u u
  | cons {u v w : α} {n : ℕ} : edge u v → EdgeWalk edge n v w →
      EdgeWalk edge (n + 1) u w

theorem EdgeWalk.append {α : Type} {edge : α → α → Prop} {n : ℕ} {u v : α}
    (h1 : EdgeWalk edge n u v) :
    ∀ {m : ℕ} {w : α}, EdgeWalk edge m v w → EdgeWalk edge (n + m) u w := by
  induction h1 with
  | nil =>
    intro m w h2
    simpa using h2
  | cons he _ ih =>
    intro m w h2
    have := EdgeWalk.cons he (ih h2)
    rwa [Nat.add_right_comm] at this

theorem EdgeWalk.split {α : Type} {edge : α → α → Prop} (a : ℕ) :
    ∀ {b : ℕ} {u w : α}, EdgeWalk edge (a + b) u w →
      ∃ m, EdgeWalk edge a u m ∧ EdgeWalk edge b m w := by
  induction a with
  | zero =>
    intro b u w h
    exact ⟨u, EdgeWalk.nil u, by simpa using h⟩
  | succ a ih =>
    intro b u w h
    have h' : EdgeWalk edge ((a + b) + 1) u w := by
      rwa [Nat.add_right_comm] at h
    cases h' with
    | cons he hrest =>
      obtain ⟨m, h1, h2⟩ := ih hrest
      exact ⟨m, EdgeWalk.cons he h1, h2⟩

/-- Savitch's recursion computes exactly "walk of length ≤ 2^k". -/
theorem boundedReach_iff_path_le_pow
    {α : Type}
    (edge : α → α → Prop)
    (k : ℕ) (u v : α) :
    BoundedReach edge k u v ↔
      ∃ n : ℕ, n ≤ 2 ^ k ∧ EdgeWalk edge n u v := by
  induction k generalizing u v with
  | zero =>
    constructor
    · intro h
      rcases h with rfl | h
      · exact ⟨0, by simp, EdgeWalk.nil _⟩
      · exact ⟨1, by simp, EdgeWalk.cons h (EdgeWalk.nil _)⟩
    · rintro ⟨n, hn, w⟩
      rcases n with _ | _ | n
      · cases w
        exact Or.inl rfl
      · cases w with
        | cons he w' =>
          cases w'
          exact Or.inr he
      · exfalso
        first | omega | (simp at hn) | (norm_num at hn)
  | succ k ih =>
    have e : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
    constructor
    · rintro ⟨m, h1, h2⟩
      obtain ⟨n1, hn1, w1⟩ := (ih u m).1 h1
      obtain ⟨n2, hn2, w2⟩ := (ih m v).1 h2
      refine ⟨n1 + n2, ?_, w1.append w2⟩
      rw [e]
      exact Nat.add_le_add hn1 hn2
    · rintro ⟨n, hn, w⟩
      rw [e] at hn
      have hsplit : EdgeWalk edge (min n (2 ^ k) + (n - min n (2 ^ k))) u v := by
        rw [show min n (2 ^ k) + (n - min n (2 ^ k)) = n from by omega]
        exact w
      obtain ⟨m, w1, w2⟩ := EdgeWalk.split (min n (2 ^ k)) hsplit
      exact ⟨m, (ih u m).2 ⟨_, Nat.min_le_right _ _, w1⟩,
                (ih m v).2 ⟨_, by omega, w2⟩⟩

/-! ## Configuration counting -/

/-- NOTE: vacuous (conclusion `True`). The real statement is an injection of
reachable configurations into `Fin (2 ^ (C * s n))`, which needs the input
head clamped to `x.length` and the work head bounded first. -/
theorem configuration_encoding_bound
    (M : NTM) :
    ∃ C : ℕ,
      ∀ (s : SpaceBound) (x : List Bool),
        (Nat.log 2 (x.length + 1) ≤ s x.length) →
        RunsInSpace M s →
        True :=
  ⟨0, fun _ _ _ _ => trivial⟩

/-! ## Intended final theorem -/

/-- Some deterministic machine ends with exactly `s n` cells used on inputs of
length `n`, staying within `s n` throughout. -/
def SpaceConstructible (s : SpaceBound) : Prop :=
  ∃ M : NTM, M.Deterministic ∧ RunsInSpace M s ∧
    ∀ x : List Bool, ∃ c : Config M,
      Reaches M x (initialConfig M x) c ∧ Accepting M c ∧
        c.work.length = s x.length

theorem savitch_intended
    (s : SpaceBound)
    (hs_constructible : SpaceConstructible s)
    (hs_log : ∀ n, Nat.log 2 (n + 1) ≤ s n) :
    True := by
  trivial

end Savitch
