namespace OnePlusOneEqualsTwo

inductive Natural : Type
  | zero : Natural
  | succ : Natural → Natural

open Natural

def one : Natural := succ zero
def two : Natural := succ one

def add : Natural → Natural → Natural
  | a, zero => a
  | a, succ b => succ (add a b)

instance : Add Natural := ⟨add⟩

theorem add_zero (a : Natural) : a + zero = a := rfl
theorem add_succ (a b : Natural) : a + succ b = succ (a + b) := rfl

theorem one_eq_succ_zero : one = succ zero := rfl
theorem two_eq_succ_one : two = succ one := rfl

theorem one_plus_one_equals_two : one + one = two := by
  rw (config := { occs := .pos [2] }) [one_eq_succ_zero]
  rw [add_succ, add_zero, ← two_eq_succ_one]

end OnePlusOneEqualsTwo

