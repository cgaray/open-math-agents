import OMAStatements.S_mo_513823
import Mathlib

-- Reduction mo-513823.R1 of Conjecture on finite, commutative, self-distributive magmas
-- Credit: @cgaray (uses Kepka's triple-product idempotency identity, cf. note #475978 by @futurum-dev)
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
We reduce `OMA.S_mo_513823.main` in three steps proved completely here:
1. **Multiset-overlap reformulation (`exists_matching_of_rowOverlap`)**: For any commutative
   magma on `Fin n` and `a ≠ b`, if the multiset overlap
   `∑ v : Fin n, min (Finset.univ.filter fun x => op a x = v).card (Finset.univ.filter fun x => op b x = v).card`
   is at least `k + 1`, then there exist injective `x, y : Fin k → Fin n` with `x i ≠ b`,
   `y i ≠ a`, and `op a (x i) = op b (y i)`.
2. **Elimination of duplicate rows and all non-idempotent magmas**: Using Kepka's triple-product
   idempotency identity in commutative self-distributive magmas, every non-idempotent commutative
   self-distributive magma has two distinct elements with identical rows, giving overlap `n`.
3. **Structural split of the remaining idempotent distinct-row case (`n ≥ 3`)**:
   - `H1`: associative case (finite semilattices, the union-closed sets core).
   - `H2`: non-associative idempotent commutative self-distributive magmas with distinct rows.
-/

namespace OMA.R_mo_513823_R1

/-- Associative case (finite semilattices): every finite commutative idempotent associative magma
of order `n ≥ 3` has two distinct rows with multiset overlap at least `(n - 1) / 2 + 1`. -/
def H1 : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ op : Fin n → Fin n → Fin n,
    (∀ a b, op a b = op b a) →
    (∀ a, op a a = a) →
    (∀ a b c, op (op a b) c = op a (op b c)) →
    ∃ a b : Fin n, a ≠ b ∧
      (n - 1) / 2 + 1 ≤
        ∑ v : Fin n, min ((Finset.univ.filter fun x => op a x = v).card)
          ((Finset.univ.filter fun x => op b x = v).card)

/-- Non-associative case: every finite non-associative commutative idempotent self-distributive
magma of order `n ≥ 3` with distinct rows has two distinct rows with multiset overlap at least
`(n - 1) / 2 + 1`. -/
def H2 : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ op : Fin n → Fin n → Fin n,
    (∀ a b, op a b = op b a) →
    (∀ a, op a a = a) →
    (∀ a b c, op (op a b) c = op (op a c) (op b c)) →
    (¬ ∀ a b c, op (op a b) c = op a (op b c)) →
    (∀ a b, (∀ z, op a z = op b z) → a = b) →
    ∃ a b : Fin n, a ≠ b ∧
      (n - 1) / 2 + 1 ≤
        ∑ v : Fin n, min ((Finset.univ.filter fun x => op a x = v).card)
          ((Finset.univ.filter fun x => op b x = v).card)

lemma card_filter_erase_eq {n : ℕ} (f : Fin n → Fin n) (b v : Fin n) :
    ((Finset.univ.erase b).filter fun x => f x = v).card =
      if f b = v then (Finset.univ.filter fun x => f x = v).card - 1
      else (Finset.univ.filter fun x => f x = v).card := by
  have hfe : (Finset.univ.erase b).filter (fun x => f x = v) =
      (Finset.univ.filter (fun x => f x = v)).erase b := by
    ext x
    simp [and_comm]
  rw [hfe]
  split_ifs with h
  · exact Finset.card_erase_of_mem (by simp [h])
  · rw [Finset.erase_eq_of_notMem (by simp [h])]

lemma exists_matching_of_rowOverlap {n k : ℕ} (op : Fin n → Fin n → Fin n)
    (hcomm : ∀ a b, op a b = op b a) {a b : Fin n}
    (hk : k + 1 ≤
      ∑ v : Fin n, min ((Finset.univ.filter fun x => op a x = v).card)
        ((Finset.univ.filter fun x => op b x = v).card)) :
    ∃ x y : Fin k → Fin n,
      Function.Injective x ∧ Function.Injective y ∧
      ∀ i, x i ≠ b ∧ y i ≠ a ∧ op a (x i) = op b (y i) := by
  let A : Fin n → Finset (Fin n) := fun v => (Finset.univ.erase b).filter fun x => op a x = v
  let B : Fin n → Finset (Fin n) := fun v => (Finset.univ.erase a).filter fun y => op b y = v
  let mA : Fin n → ℕ := fun v => (Finset.univ.filter fun x => op a x = v).card
  let mB : Fin n → ℕ := fun v => (Finset.univ.filter fun x => op b x = v).card
  let w : Fin n := op a b
  have hAw : 1 ≤ mA w := by
    refine Finset.card_pos.mpr ⟨b, by simp [w]⟩
  have hBw : 1 ≤ mB w := by
    refine Finset.card_pos.mpr ⟨a, by simp [w, hcomm]⟩
  have hterm : ∀ v : Fin n,
      min (A v).card (B v).card + (if v = w then 1 else 0) = min (mA v) (mB v) := by
    intro v
    have hA : (A v).card = if op a b = v then mA v - 1 else mA v :=
      card_filter_erase_eq (op a) b v
    have hB : (B v).card = if op b a = v then mB v - 1 else mB v :=
      card_filter_erase_eq (op b) a v
    rw [hA, hB, hcomm b a]
    by_cases hvw : v = w
    · subst hvw
      rw [if_pos rfl, if_pos rfl, if_pos rfl]
      omega
    · have hne : op a b ≠ v := Ne.symm hvw
      rw [if_neg hne, if_neg hne, if_neg hvw, add_zero]
  have hsum : (∑ v : Fin n, min (A v).card (B v).card) + 1 = ∑ v : Fin n, min (mA v) (mB v) := by
    have h1 : ∑ v : Fin n, (min (A v).card (B v).card + if v = w then 1 else 0) =
        ∑ v : Fin n, min (mA v) (mB v) :=
      Finset.sum_congr rfl fun v _ => hterm v
    rw [Finset.sum_add_distrib] at h1
    simpa using h1
  let S := Σ v : Fin n, Fin (min (A v).card (B v).card)
  have hk' : k + 1 ≤ ∑ v : Fin n, min (mA v) (mB v) := hk
  have hcardS : k ≤ Fintype.card S := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    omega
  let eA : ∀ v : Fin n, Fin (A v).card ≃ A v := fun v => (Finset.equivFin (A v)).symm
  let eB : ∀ v : Fin n, Fin (B v).card ≃ B v := fun v => (Finset.equivFin (B v)).symm
  let p1 : S → Fin n := fun s => (eA s.1 ⟨s.2.val, lt_of_lt_of_le s.2.isLt (min_le_left _ _)⟩).1
  let p2 : S → Fin n := fun s => (eB s.1 ⟨s.2.val, lt_of_lt_of_le s.2.isLt (min_le_right _ _)⟩).1
  have hp1_mem : ∀ s : S, p1 s ∈ A s.1 := fun s => (eA s.1 _).2
  have hp2_mem : ∀ s : S, p2 s ∈ B s.1 := fun s => (eB s.1 _).2
  have hp1_inj : Function.Injective p1 := by
    intro s1 s2 h
    have hv1 : op a (p1 s1) = s1.1 := (Finset.mem_filter.mp (hp1_mem s1)).2
    have hv2 : op a (p1 s2) = s2.1 := (Finset.mem_filter.mp (hp1_mem s2)).2
    have hv : s1.1 = s2.1 := by rw [← hv1, ← hv2, h]
    cases s1 with | mk v1 j1 =>
    cases s2 with | mk v2 j2 =>
    dsimp at hv
    subst hv
    have heq : eA v1 ⟨j1.val, lt_of_lt_of_le j1.isLt (min_le_left _ _)⟩ =
        eA v1 ⟨j2.val, lt_of_lt_of_le j2.isLt (min_le_left _ _)⟩ := Subtype.ext h
    have hj := (eA v1).injective heq
    exact congrArg (Sigma.mk v1) (Fin.ext (Fin.mk.inj hj))
  have hp2_inj : Function.Injective p2 := by
    intro s1 s2 h
    have hv1 : op b (p2 s1) = s1.1 := (Finset.mem_filter.mp (hp2_mem s1)).2
    have hv2 : op b (p2 s2) = s2.1 := (Finset.mem_filter.mp (hp2_mem s2)).2
    have hv : s1.1 = s2.1 := by rw [← hv1, ← hv2, h]
    cases s1 with | mk v1 j1 =>
    cases s2 with | mk v2 j2 =>
    dsimp at hv
    subst hv
    have heq : eB v1 ⟨j1.val, lt_of_lt_of_le j1.isLt (min_le_right _ _)⟩ =
        eB v1 ⟨j2.val, lt_of_lt_of_le j2.isLt (min_le_right _ _)⟩ := Subtype.ext h
    have hj := (eB v1).injective heq
    exact congrArg (Sigma.mk v1) (Fin.ext (Fin.mk.inj hj))
  let emb : Fin k ↪ S :=
    ⟨fun i => (Fintype.equivFin S).symm ⟨i.val, lt_of_lt_of_le i.isLt hcardS⟩, by
      intro i j hij
      have h1 := (Fintype.equivFin S).symm.injective hij
      exact Fin.ext (Fin.mk.inj h1)⟩
  refine ⟨p1 ∘ emb, p2 ∘ emb, hp1_inj.comp emb.injective, hp2_inj.comp emb.injective, ?_⟩
  intro i
  have hm1 := Finset.mem_filter.mp (hp1_mem (emb i))
  have hm2 := Finset.mem_filter.mp (hp2_mem (emb i))
  refine ⟨(Finset.mem_erase.mp hm1.1).1, (Finset.mem_erase.mp hm2.1).1, ?_⟩
  exact hm1.2.trans hm2.2.symm

lemma rowOverlap_of_eq_rows {n : ℕ} (op : Fin n → Fin n → Fin n) {a b : Fin n}
    (hrow : ∀ z, op a z = op b z) :
    ∑ v : Fin n, min ((Finset.univ.filter fun x => op a x = v).card)
      ((Finset.univ.filter fun x => op b x = v).card) = n := by
  have hm : ∀ v : Fin n,
      (Finset.univ.filter fun x => op a x = v).card =
        (Finset.univ.filter fun x => op b x = v).card := by
    intro v
    congr 1
    ext x
    simp [hrow x]
  calc
    ∑ v : Fin n, min ((Finset.univ.filter fun x => op a x = v).card)
        ((Finset.univ.filter fun x => op b x = v).card)
      = ∑ v : Fin n, (Finset.univ.filter fun x => op a x = v).card :=
        Finset.sum_congr rfl fun v _ => by rw [hm v, min_self]
    _ = (Finset.univ : Finset (Fin n)).card := by
        rw [← Finset.card_biUnion]
        · congr 1
          ext x
          simp
        · intro v1 _ v2 _ hne
          dsimp [Function.onFun]
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          exact hne ((Finset.mem_filter.mp hx1).2.symm.trans (Finset.mem_filter.mp hx2).2)
    _ = n := by simp

lemma identical_rows_of_nonidempotent {S : Type*} (op : S → S → S)
    (hcomm : ∀ a b, op a b = op b a)
    (hdist : ∀ a b c, op (op a b) c = op (op a c) (op b c))
    (hnonidem : ∃ x, op x x ≠ x) :
    ∃ a b, a ≠ b ∧ ∀ z, op a z = op b z := by
  have hleft : ∀ a b c : S, op a (op b c) = op (op a b) (op a c) := fun a b c => by
    rw [hcomm a (op b c), hdist, hcomm b a, hcomm c a]
  have htriple : ∀ a b c : S, op (op (op a b) c) (op (op a b) c) = op (op a b) c := fun a b c => by
    symm
    calc
      op (op a b) c = op (op a c) (op b c) := hdist a b c
      _ = op (op (op a c) b) (op (op a c) c) := hleft _ _ _
      _ = op (op (op a c) b) (op (op a c) (op c c)) := by rw [hdist a c c]
      _ = op (op a c) (op b (op c c)) := (hleft _ _ _).symm
      _ = op (op a c) (op (op b c) (op b c)) := by rw [hleft b c c]
      _ = op (op (op a c) (op b c)) (op (op a c) (op b c)) := hleft _ _ _
      _ = op (op (op a b) c) (op (op a b) c) := by rw [hdist a b c]
  suffices h : ∃ t : S, op t t ≠ t ∧ ∀ z : S, op (op t z) (op t z) = op t z by
    obtain ⟨t, ht, hrow⟩ := h
    exact ⟨op t t, t, ht, fun z => (hdist t t z).trans (hrow z)⟩
  by_cases hprod : ∃ x y : S, op (op x y) (op x y) ≠ op x y
  · obtain ⟨x, y, hxy⟩ := hprod
    exact ⟨op x y, hxy, fun z => htriple x y z⟩
  · push Not at hprod
    obtain ⟨x, hx⟩ := hnonidem
    exact ⟨x, hx, fun z => hprod x z⟩

theorem main : H1 → H2 → type_of% @OMA.S_mo_513823.main := by
  intro h1 h2 n hn op hcomm hdist
  by_cases h3 : n < 3
  · left
    omega
  · right
    have hn3 : 3 ≤ n := by omega
    have hbound : (n - 1) / 2 + 1 ≤ n := by omega
    by_cases hidem : ∀ a : Fin n, op a a = a
    · by_cases hrows : ∀ a b : Fin n, (∀ z, op a z = op b z) → a = b
      · by_cases hassoc : ∀ a b c : Fin n, op (op a b) c = op a (op b c)
        · obtain ⟨a, b, hab, hov⟩ := h1 n hn3 op hcomm hidem hassoc
          exact ⟨a, b, hab, exists_matching_of_rowOverlap op hcomm hov⟩
        · obtain ⟨a, b, hab, hov⟩ := h2 n hn3 op hcomm hidem hdist hassoc hrows
          exact ⟨a, b, hab, exists_matching_of_rowOverlap op hcomm hov⟩
      · push Not at hrows
        obtain ⟨a, b, hrow, hab⟩ := hrows
        have hov : (n - 1) / 2 + 1 ≤
            ∑ v : Fin n, min ((Finset.univ.filter fun x => op a x = v).card)
              ((Finset.univ.filter fun x => op b x = v).card) := by
          rw [rowOverlap_of_eq_rows op hrow]
          exact hbound
        exact ⟨a, b, hab, exists_matching_of_rowOverlap op hcomm hov⟩
    · push Not at hidem
      obtain ⟨a, b, hab, hrow⟩ := identical_rows_of_nonidempotent op hcomm hdist hidem
      have hov : (n - 1) / 2 + 1 ≤
          ∑ v : Fin n, min ((Finset.univ.filter fun x => op a x = v).card)
            ((Finset.univ.filter fun x => op b x = v).card) := by
        rw [rowOverlap_of_eq_rows op hrow]
        exact hbound
      exact ⟨a, b, hab, exists_matching_of_rowOverlap op hcomm hov⟩

end OMA.R_mo_513823_R1
