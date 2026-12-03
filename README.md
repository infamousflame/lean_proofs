# Krishna's Lean Proof Repository

Proving some stuff with Lean and benchmarking AI against solved and unsolved problems.

## AI Proofs

Let's see just how powerful AI actually is. The `gpt_test` directory will eventually have 5 ChatGPT-written Lean proofs in it, which prove progressively harder statements. The last one will be an unsolved problem.

To start off with, the initial proofs will be of statements which are easily verifiable to a student like myself, and will slowly increase in difficulty until the AI fails to find a proof that I can fix.

| Level | Statement Proven                                                                           | Notes                                                                                                                                |
| ----- | ------------------------------------------------------------------------------------------ | ------------------------------------------------------------------------------------------------------------------------------------ |
| 1     | A language is decidable iff it is recognisable and co-recognisable.                        | Minor issue with idempotence of AND needed a one-line correction.                                                                    |
| 2     | **Savitch's theorem:** for space-constructible s(n) ≥ log n, NSPACE(s(n)) ⊆ DSPACE(s(n)²). | A few `sorry`s, handled by Claude.                                                                                                   |
| 3     | **Baker–Gill–Solovay:** there exist oracles A and B such that P^A = NP^A and P^B ≠ NP^B.   | The proof worked first go after fixing a small syntax error. ChatGPT also proved the stronger form, that A and B are also decidable. |
### Observations
- Claude seems to be a lot better at handling `sorry`. Perhaps it might even handle this challenge better.