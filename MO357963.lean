import Mathlib.Data.Finset.Max
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.Ring

/-!
The maximum-of-a-cycle argument for MathOverflow 357963. The hypotheses state
the arithmetic facts needed in the written proof.
-/

open Finset
open Function

namespace MO357963

private lemma iterate_zero {f : ℕ → ℕ} (hzero : f 0 = 0) (j : ℕ) :
    f^[j] 0 = 0 := by
  induction j with
  | zero => rfl
  | succ j ih => rw [iterate_succ_apply, hzero, ih]

theorem no_positive_period_of_local_growth {f : ℕ → ℕ}
    (hzero : f 0 = 0)
    (hstep : ∀ m : ℕ, 0 < m → (∃ x : ℕ, f x = m) → (∃ i : ℕ, f^[i] m = 0) ∨ ∃ i : ℕ, m < f^[i] m)
    {n k : ℕ} (hn : 0 < n) (hk : 0 < k) : f^[k] n ≠ n := by
  intro hperiod
  have hreduce (i : ℕ) : f^[i] n = f^[i % k] n := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      by_cases hi : i < k
      · rw [Nat.mod_eq_of_lt hi]
      · have hk' : i - k < i := by omega
        calc
          f^[i] n = f^[i - k + k] n := by congr 2; omega
          _ = f^[i - k] n := by rw [iterate_add_apply, hperiod]
          _ = f^[(i - k) % k] n := ih (i - k) hk'
          _ = f^[i % k] n := by
            have heq : i - k + k = i := by omega
            rw [← Nat.add_mod_right (i - k) k, heq]
  let values := (range k).image (fun i => f^[i] n)
  have hnmem : n ∈ values := mem_image.mpr ⟨0, mem_range.mpr hk, rfl⟩
  let m := values.max' ⟨n, hnmem⟩
  have hmmem : m ∈ values := max'_mem _ _
  have hmpos : 0 < m := hn.trans_le (le_max' _ _ hnmem)
  obtain ⟨j, hj, hjm⟩ := mem_image.mp hmmem
  have hvisited (i : ℕ) : f^[i] m ∈ values := by
    rw [← hjm, ← iterate_add_apply, hreduce]
    exact mem_image.mpr ⟨(i + j) % k, mem_range.mpr (Nat.mod_lt _ hk), rfl⟩
  have himage : ∃ x : ℕ, f x = m := by
    refine ⟨f^[k - 1 + j] n, ?_⟩
    rw [← hjm, ← iterate_succ_apply' f, Nat.succ_eq_add_one]
    rw [show k - 1 + j + 1 = j + k by omega, iterate_add_apply, hperiod]
  rcases hstep m hmpos himage with ⟨i, hi⟩ | ⟨i, hi⟩
  · have hnj : f^[k - j] m = n := by
      rw [← hjm, ← iterate_add_apply, Nat.sub_add_cancel (Nat.le_of_lt (mem_range.mp hj)), hperiod]
    have hn0 : f^[k - j + i] m = 0 := by rw [iterate_add_apply, hi, iterate_zero hzero]
    have hni : f^[i] n = 0 := by
      rw [← hnj, ← iterate_add_apply, Nat.add_comm]
      exact hn0
    have hni' : f^[i % k] n = 0 := (hreduce i).symm.trans hni
    have hsum : f^[k - i % k + i % k] n = 0 := by
      rw [iterate_add_apply, hni', iterate_zero hzero]
    rw [Nat.sub_add_cancel (Nat.le_of_lt (Nat.mod_lt _ hk)), hperiod] at hsum
    omega
  · exact (not_lt_of_ge (le_max' _ _ (hvisited i))) hi

theorem square_escape_bound {p v : ℕ} (hp : 3 < p)
    (hv : 2 * (p - 1) ^ 2 + 1 ≤ v) : p ^ 2 < v := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt hp)
  have heq : 2 * ((3 + k) - 1) ^ 2 + 1 = (3 + k) ^ 2 + (k + 2) * k := by
    rw [show 3 + k - 1 = k + 2 by omega]
    ring
  have hk : 0 < (k + 2) * k := Nat.mul_pos (by omega) (by omega)
  omega

#print axioms no_positive_period_of_local_growth
#print axioms square_escape_bound

end MO357963
