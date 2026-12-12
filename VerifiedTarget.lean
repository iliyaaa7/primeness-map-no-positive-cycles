-- Adapted from Left to Solve, statements/mo-357963.lean (Apache-2.0).
-- https://github.com/lefttosolve2/open-math-agents/blob/main/statements/mo-357963.lean
-- Upstream Git blob 64fa11f5d2109a7736b79cc40f1a01f0de2ebd90. See upstream/NOTICE.
-- Narrowed imports and replaced the target stub with a proof named verified.
-- Proof developed with OpenAI Codex for Iliya Ravesh.
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.IntervalCases
namespace OMA.S_mo_357963

/-- `δ(n)`: the number of pairs `(a, b)` with `1 < a < n`, `1 < b < n`, `n ∣ a * b`. -/
def delta (n : ℕ) : ℕ :=
  ((Finset.Ioo 1 n ×ˢ Finset.Ioo 1 n).filter (fun p : ℕ × ℕ => n ∣ p.1 * p.2)).card

set_option maxHeartbeats 16000000 in
theorem verified : delta 6 = 4 ∧ delta 4 = 1 ∧ delta 1 = 0 ∧ delta 12 = 17 ∧ delta 17 = 0 ∧
    ∀ n : ℕ, 1 ≤ n → n ≤ 60 → delta n % 4 = (if 4 ∣ n then 1 else 0) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, ?_⟩
  intro n h h'
  interval_cases n <;> decide +kernel
#print axioms verified
end OMA.S_mo_357963
