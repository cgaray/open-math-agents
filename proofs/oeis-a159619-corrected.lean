import OMAStatements.S_oeis_a159619

/-! Corrected shift for https://oeis.org/A159619 with https://oeis.org/A026491 indexed from 0. -/

namespace OMA.S_oeis_a159619

private lemma highBit {n k : ℕ} (h : n < 2 ^ k) :
    ones (n + 2 ^ k) = ones n + 1 := by
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le ((Nat.digits_length_le_iff (by decide : 1 < 2) n).mpr h)
  have e := Nat.digits_append_zeroes_append_digits (n := n) (k := r)
    (by decide : 1 < 2) (by decide : 0 < 1)
  rw [← hr, mul_one] at e
  unfold ones
  rw [← e, List.count_append, List.count_append, List.count_replicate]
  simp

private lemma blockParity (k n : ℕ) (h : n < 2 ^ k) :
    (thueBlock k)[n]? = some (1 + ones n % 2) := by
  have len (j : ℕ) : (thueBlock j).length = 2 ^ j := by
    induction j with
    | zero => rfl
    | succ j ih => simp [thueBlock, ih, pow_succ, mul_two]
  induction k generalizing n with
  | zero =>
    have : n = 0 := by simpa using h
    subst n
    decide
  | succ k ih =>
    rw [thueBlock]
    by_cases hn : n < 2 ^ k
    · rw [List.getElem?_append_left (by rwa [len]), ih n hn]
    rw [pow_succ] at h
    have hl : n - 2 ^ k < 2 ^ k := by omega
    have e := highBit hl
    rw [Nat.sub_add_cancel (by omega)] at e
    rw [List.getElem?_append_right (by rw [len]; omega), len, List.getElem?_map,
      ih _ hl, Option.map_some, e]
    congr 1
    omega

private lemma parityCode (n : ℕ) : a001285 n = 1 + ones n % 2 := by
  rw [a001285, List.getD_eq_getElem?_getD, blockParity n n Nat.lt_two_pow_self]
  rfl

-- Two successive fresh high bits give candidates of opposite parity.
private lemma candidates (b n : ℕ) :
    {m : ℕ | b < m ∧ ones m % 2 = ones n % 2}.Nonempty := by
  have hb : b < 2 ^ b := Nat.lt_two_pow_self
  have e := highBit hb
  have f := highBit (show b + 2 ^ b < 2 ^ (b + 1) by rw [pow_succ]; omega)
  by_cases h : ones (b + 2 ^ b) % 2 = ones n % 2
  · exact ⟨_, by omega, h⟩
  · exact ⟨b + 2 ^ b + 2 ^ (b + 1), by omega, by omega⟩

/-- The intended identity, in successor form to avoid truncated subtraction. -/
theorem corrected (n : ℕ) (hn : 1 ≤ n) : a026491 (n + 1) = a n + 1 := by
  induction n, hn using Nat.le_induction with
  | base =>
    have first : a026491 1 = 4 := by
      rw [a026491, a026491]
      refine (Nat.sInf_le (by decide)).antisymm ?_
      have h := Nat.sInf_mem (s := {k : ℕ | 1 < k ∧ a001285 (k - 1) = a001285 0})
        ⟨4, by decide⟩
      generalize sInf (_ : Set ℕ) = m at h ⊢
      by_contra! lt
      interval_cases m <;> revert h <;> decide
    rw [a026491, first, a]
    apply le_antisymm
    · exact Nat.sInf_le (by decide)
    · exact (Nat.sInf_mem (s := {k : ℕ | 4 < k ∧ a001285 (k - 1) = a001285 1})
        ⟨5, by decide⟩).1
  | succ n hn ih =>
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    rw [a026491, ih, a.eq_3 j]
    let S := {m : ℕ | a (j + 1) < m ∧ ones m % 2 = ones (j + 2) % 2}
    let T := {k : ℕ | a (j + 1) + 1 < k ∧ a001285 (k - 1) = a001285 (j + 2)}
    have hs : sInf S ∈ S := Nat.sInf_mem (candidates _ _)
    have ht : sInf S + 1 ∈ T := by
      refine ⟨Nat.succ_lt_succ hs.1, ?_⟩
      rw [parityCode, parityCode, Nat.add_sub_cancel, hs.2]
    refine (Nat.sInf_le ht).antisymm ?_
    obtain ⟨hlt, he⟩ := Nat.sInf_mem (s := T) ⟨_, ht⟩
    rw [parityCode, parityCode] at he
    have : sInf T - 1 ∈ S := ⟨by omega, Nat.add_left_cancel he⟩
    change sInf S + 1 ≤ sInf T
    have := Nat.sInf_le this
    omega

end OMA.S_oeis_a159619
