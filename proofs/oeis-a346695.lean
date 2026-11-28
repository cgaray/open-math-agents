import OMAStatements.S_oeis_a346695
import Mathlib

-- Problem: A346695: density of numbers with more divisors than binary digits is 0
-- Upstream: statements/oeis-a346695.lean (declaration OMA.S_oeis_a346695.main)
-- Credit: @cgaray

open Filter Topology

namespace OMA_oeis_a346695

private lemma card_filter_dvd_Icc (d X : ℕ) (hd : 0 < d) :
    ((Finset.Icc 1 X).filter (fun k => d ∣ k)).card = X / d := by
  have hbij : ((Finset.Icc 1 X).filter (fun k => d ∣ k)).card = (Finset.Icc 1 (X / d)).card := by
    symm
    refine Finset.card_bij (fun q _ => q * d) ?_ ?_ ?_
    · intro q hq
      rw [Finset.mem_Icc] at hq
      rw [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨by nlinarith, ?_⟩, dvd_mul_left d q⟩
      calc q * d ≤ (X / d) * d := Nat.mul_le_mul_right d hq.2
        _ ≤ X := Nat.div_mul_le_self X d
    · intro q₁ _ q₂ _ h
      exact Nat.eq_of_mul_eq_mul_right hd h
    · intro k hk
      rw [Finset.mem_filter, Finset.mem_Icc] at hk
      rcases hk.2 with ⟨q, rfl⟩
      refine ⟨q, Finset.mem_Icc.mpr ⟨?_, ?_⟩, mul_comm q d⟩
      · by_contra hq0
        have : q = 0 := by omega
        subst this; simp at hk
      · exact (Nat.le_div_iff_mul_le hd).mpr (by linarith [hk.1.2, mul_comm q d])
  rw [hbij]
  simp [Nat.card_Icc]

private lemma nat_div_cast_le (X d : ℕ) : ((X / d : ℕ) : ℝ) ≤ (X : ℝ) / (d : ℝ) := by
  rcases eq_or_ne d 0 with rfl | hd
  · simp
  · have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd)
    rw [le_div_iff₀ hd_pos]
    exact_mod_cast Nat.div_mul_le_self X d

private noncomputable def theta (k : ℕ) : ℝ :=
  ∑ p ∈ (Finset.range (k + 1)).filter Nat.Prime, Real.log (p : ℝ)

private lemma theta_le (k : ℕ) : theta k ≤ (k : ℝ) * Real.log 4 := by
  have hprod : ((primorial k : ℕ) : ℝ) =
      ∏ p ∈ (Finset.range (k + 1)).filter Nat.Prime, (p : ℝ) := by
    simp [primorial, Nat.cast_prod]
  have hlog : Real.log ((primorial k : ℕ) : ℝ) = theta k := by
    rw [hprod, Real.log_prod (fun p hp => Nat.cast_ne_zero.mpr (Finset.mem_filter.mp hp).2.ne_zero)]
    rfl
  rw [← hlog]
  have hle : ((primorial k : ℕ) : ℝ) ≤ (4 : ℝ) ^ k := by
    exact_mod_cast primorial_le_four_pow k
  have hpos : (0 : ℝ) < ((primorial k : ℕ) : ℝ) := Nat.cast_pos.mpr (primorial_pos k)
  calc Real.log ((primorial k : ℕ) : ℝ)
      ≤ Real.log ((4 : ℝ) ^ k) := Real.log_le_log hpos hle
    _ = (k : ℝ) * Real.log 4 := by rw [Real.log_pow]

private lemma theta_step {k : ℕ} (hk : 1 ≤ k) :
    theta k - theta (k - 1) = if k.Prime then Real.log (k : ℝ) else 0 := by
  have hk1 : k - 1 + 1 = k := by omega
  unfold theta
  rw [hk1, Finset.range_add_one, Finset.filter_insert]
  split_ifs with hp
  · rw [Finset.sum_insert (by simp)]
    ring
  · ring

private lemma inv_k_log_k_le {k : ℕ} (hk : 3 ≤ k) :
    1 / ((k : ℝ) * Real.log (k : ℝ)) ≤
      Real.log (Real.log (k : ℝ)) - Real.log (Real.log ((k - 1 : ℕ) : ℝ)) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hk1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_k_pos : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < k by omega))
  have hlog_k1_pos : 0 < Real.log ((k - 1 : ℕ) : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < k - 1 by omega))
  have h1 : 1 / (k : ℝ) ≤ Real.log (k : ℝ) - Real.log ((k - 1 : ℕ) : ℝ) := by
    have hdiv : ((k - 1 : ℕ) : ℝ) / (k : ℝ) = 1 - 1 / (k : ℝ) := by
      have : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
      rw [this]; field_simp [ne_of_gt hk_pos]
    have hlog := Real.one_sub_inv_le_log_of_pos (div_pos hk_pos hk1_pos)
    rw [inv_div, hdiv, Real.log_div (ne_of_gt hk_pos) (ne_of_gt hk1_pos)] at hlog
    linarith
  have h2 : (Real.log (k : ℝ) - Real.log ((k - 1 : ℕ) : ℝ)) / Real.log (k : ℝ) ≤
      Real.log (Real.log (k : ℝ)) - Real.log (Real.log ((k - 1 : ℕ) : ℝ)) := by
    have hlog := Real.one_sub_inv_le_log_of_pos (div_pos hlog_k_pos hlog_k1_pos)
    rw [inv_div, Real.log_div (ne_of_gt hlog_k_pos) (ne_of_gt hlog_k1_pos)] at hlog
    have hsub : 1 - Real.log ((k - 1 : ℕ) : ℝ) / Real.log (k : ℝ) =
        (Real.log (k : ℝ) - Real.log ((k - 1 : ℕ) : ℝ)) / Real.log (k : ℝ) := by
      field_simp [ne_of_gt hlog_k_pos]
    linarith
  have h3 : 1 / ((k : ℝ) * Real.log (k : ℝ)) ≤
      (Real.log (k : ℝ) - Real.log ((k - 1 : ℕ) : ℝ)) / Real.log (k : ℝ) := by
    rw [show 1 / ((k : ℝ) * Real.log (k : ℝ)) = (1 / (k : ℝ)) / Real.log (k : ℝ) by ring]
    exact div_le_div_of_nonneg_right h1 hlog_k_pos.le
  exact le_trans h3 h2

private lemma sum_inv_primes_le {N : ℕ} (hN : 3 ≤ N) :
    ∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤
      Real.log 4 * (Real.log (Real.log (N : ℝ)) + 5) := by
  let a : ℕ → ℝ := fun k => 1 / ((k : ℝ) * Real.log (k : ℝ))
  have ha_anti : ∀ k : ℕ, 2 ≤ k → a (k + 1) ≤ a k := by
    intro k hk
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
    have hlog_pos : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < k by omega))
    have hlog_le : Real.log (k : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) :=
      Real.log_le_log hk_pos (by exact_mod_cast (show k ≤ k + 1 by omega))
    have hk_le : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (show k ≤ k + 1 by omega)
    exact one_div_le_one_div_of_le (mul_pos hk_pos hlog_pos)
      (mul_le_mul hk_le hlog_le hlog_pos.le (by positivity))
  have hsbp : ∀ M : ℕ, 2 ≤ M →
      ∑ k ∈ Finset.Icc 2 M, (theta k - theta (k - 1)) * a k =
      theta M * a M + ∑ k ∈ Finset.Icc 2 (M - 1), theta k * (a k - a (k + 1)) := by
    intro M hM
    induction M with
    | zero => omega
    | succ M ih =>
      rcases eq_or_lt_of_le hM with hEq | hLt
      · have hM1 : M = 1 := by omega
        subst hM1
        have hth1 : theta 1 = 0 := by
          unfold theta
          have : (Finset.range 2).filter Nat.Prime = ∅ := by decide
          rw [this]; simp
        simp [hth1]
      · have hM2 : 2 ≤ M := by omega
        rw [Finset.sum_Icc_succ_top (by omega), ih hM2]
        have hIcc : Finset.Icc 2 M = insert M (Finset.Icc 2 (M - 1)) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnot : M ∉ Finset.Icc 2 (M - 1) := by simp only [Finset.mem_Icc]; omega
        rw [show M + 1 - 1 = M by omega, hIcc, Finset.sum_insert hnot]
        ring
  have hlhs : ∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime, (1 : ℝ) / (p : ℝ) =
      ∑ k ∈ Finset.Icc 2 N, (theta k - theta (k - 1)) * a k := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl (fun k hk => ?_)
    rw [Finset.mem_Icc] at hk
    rw [theta_step (by omega)]
    split_ifs with hp
    · have hlog_ne : Real.log (k : ℝ) ≠ 0 :=
        ne_of_gt (Real.log_pos (by exact_mod_cast (show 1 < k by omega)))
      simp only [a]
      field_simp [hlog_ne]
    · simp
  rw [hlhs, hsbp N (by omega)]
  have hterm1 : theta N * a N ≤ (N : ℝ) * Real.log 4 * a N := by
    have haN : 0 ≤ a N := by
      have : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
      positivity
    exact mul_le_mul_of_nonneg_right (theta_le N) haN
  have hterm2 : ∑ k ∈ Finset.Icc 2 (N - 1), theta k * (a k - a (k + 1)) ≤
      Real.log 4 * ∑ k ∈ Finset.Icc 2 (N - 1), (k : ℝ) * (a k - a (k + 1)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun k hk => ?_)
    rw [Finset.mem_Icc] at hk
    have hdiff : 0 ≤ a k - a (k + 1) := sub_nonneg.mpr (ha_anti k hk.1)
    have := mul_le_mul_of_nonneg_right (theta_le k) hdiff
    linarith
  have htel_k : ∀ M : ℕ, 3 ≤ M →
      (M : ℝ) * a M + ∑ k ∈ Finset.Icc 2 (M - 1), (k : ℝ) * (a k - a (k + 1)) =
      a M + 2 * a 2 + ∑ k ∈ Finset.Icc 3 (M - 1), a k := by
    intro M hM
    induction M with
    | zero => omega
    | succ M ih =>
      rcases eq_or_lt_of_le hM with hEq | hLt
      · have hM2 : M = 2 := by omega
        subst hM2
        norm_num
        ring
      · have hM3 : 3 ≤ M := by omega
        have hIcc1 : Finset.Icc 2 M = insert M (Finset.Icc 2 (M - 1)) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hIcc2 : Finset.Icc 3 M = insert M (Finset.Icc 3 (M - 1)) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnot1 : M ∉ Finset.Icc 2 (M - 1) := by simp only [Finset.mem_Icc]; omega
        have hnot2 : M ∉ Finset.Icc 3 (M - 1) := by simp only [Finset.mem_Icc]; omega
        rw [show M + 1 - 1 = M by omega, hIcc1, hIcc2, Finset.sum_insert hnot1, Finset.sum_insert hnot2]
        have hih := ih hM3
        push_cast
        linarith
  have hsum_a : ∑ k ∈ Finset.Icc 3 (N - 1), a k ≤
      Real.log (Real.log (N : ℝ)) - Real.log (Real.log (2 : ℝ)) := by
    have htel : ∀ M : ℕ, 2 ≤ M →
        ∑ k ∈ Finset.Icc 3 M, (Real.log (Real.log (k : ℝ)) - Real.log (Real.log ((k - 1 : ℕ) : ℝ))) =
        Real.log (Real.log (M : ℝ)) - Real.log (Real.log (2 : ℝ)) := by
      intro M hM
      induction M with
      | zero => omega
      | succ M ih =>
        rcases eq_or_lt_of_le hM with hEq | hLt
        · have hM1 : M = 1 := by omega
          subst hM1; simp
        · rw [Finset.sum_Icc_succ_top (by omega), ih (by omega)]
          simp only [Nat.add_sub_cancel]
          ring
    have hle1 : ∑ k ∈ Finset.Icc 3 (N - 1), a k ≤
        ∑ k ∈ Finset.Icc 3 (N - 1),
          (Real.log (Real.log (k : ℝ)) - Real.log (Real.log ((k - 1 : ℕ) : ℝ))) :=
      Finset.sum_le_sum (fun k hk => inv_k_log_k_le (Finset.mem_Icc.mp hk).1)
    rw [htel (N - 1) (by omega)] at hle1
    have hmono : Real.log (Real.log ((N - 1 : ℕ) : ℝ)) ≤ Real.log (Real.log (N : ℝ)) := by
      refine Real.log_le_log (Real.log_pos (by exact_mod_cast (show 1 < N - 1 by omega))) ?_
      exact Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast (show N - 1 ≤ N by omega))
    linarith
  have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have ha2_le : 2 * a 2 ≤ 2 := by
    simp only [a, Nat.cast_ofNat]
    rw [show 2 * (1 / (2 * Real.log 2)) = 1 / Real.log 2 by ring]
    rw [div_le_iff₀ (by linarith)]
    linarith
  have haN_le : a N ≤ 1 := by
    have hle : a N ≤ a 2 := by
      have hN2 : 2 ≤ N := by omega
      have hlog : Real.log 2 ≤ Real.log (N : ℝ) := Real.log_le_log (by norm_num) (by exact_mod_cast hN2)
      have h2N : (2 : ℝ) ≤ N := by exact_mod_cast hN2
      have hlog2_pos : (0 : ℝ) < Real.log 2 := by linarith
      simp only [a, Nat.cast_ofNat]
      exact one_div_le_one_div_of_le (by positivity) (mul_le_mul h2N hlog hlog2_pos.le (by positivity))
    linarith
  have hneg_log_log2 : -Real.log (Real.log (2 : ℝ)) ≤ 1 := by
    have h1 := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < Real.log 2 by linarith)
    have h2 : (Real.log 2)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]
      linarith
    linarith
  have hlog4_pos : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hcomb : (N : ℝ) * a N + ∑ k ∈ Finset.Icc 2 (N - 1), (k : ℝ) * (a k - a (k + 1)) ≤
      Real.log (Real.log (N : ℝ)) + 5 := by
    rw [htel_k N hN]
    linarith
  have hfinal := mul_le_mul_of_nonneg_left hcomb hlog4_pos
  linarith

private noncomputable def cConst : ℝ := 41 / 40

private noncomputable def gFunc (d : ℕ) : ℝ :=
  if d = 0 then 0 else ∏ p ∈ d.primeFactors, (cConst - 1) * cConst ^ (d.factorization p - 1)

private lemma gFunc_nonneg (d : ℕ) : 0 ≤ gFunc d := by
  unfold gFunc
  split_ifs
  · exact le_rfl
  · refine Finset.prod_nonneg (fun p _ => ?_)
    have hc1 : (0 : ℝ) ≤ cConst - 1 := by unfold cConst; norm_num
    have hc0 : (0 : ℝ) ≤ cConst := by unfold cConst; norm_num
    positivity

private lemma gFunc_mul_coprime {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hcop : a.Coprime b) :
    gFunc (a * b) = gFunc a * gFunc b := by
  unfold gFunc
  have hab : a * b ≠ 0 := mul_ne_zero ha hb
  rw [if_neg hab, if_neg ha, if_neg hb, Nat.primeFactors_mul ha hb]
  rw [Finset.prod_union hcop.disjoint_primeFactors]
  congr 1
  · refine Finset.prod_congr rfl (fun p hp => ?_)
    have hnot : p ∉ b.primeFactors := Finset.disjoint_left.mp hcop.disjoint_primeFactors hp
    have hb0 : b.factorization p = 0 := by
      by_contra h
      exact hnot (Nat.mem_primeFactors.mpr ⟨(Nat.mem_primeFactors.mp hp).1,
        (Nat.prime_of_mem_primeFactors hp).dvd_iff_one_le_factorization hb |>.mpr (by omega), hb⟩)
    rw [Nat.factorization_mul ha hb, Finsupp.add_apply, hb0, add_zero]
  · refine Finset.prod_congr rfl (fun p hp => ?_)
    have hnot : p ∉ a.primeFactors := Finset.disjoint_right.mp hcop.disjoint_primeFactors hp
    have ha0 : a.factorization p = 0 := by
      by_contra h
      exact hnot (Nat.mem_primeFactors.mpr ⟨(Nat.mem_primeFactors.mp hp).1,
        (Nat.prime_of_mem_primeFactors hp).dvd_iff_one_le_factorization ha |>.mpr (by omega), ha⟩)
    rw [Nat.factorization_mul ha hb, Finsupp.add_apply, ha0, zero_add]

private lemma gFunc_prime_pow {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) :
    gFunc (p ^ e) = (cConst - 1) * cConst ^ (e - 1) := by
  unfold gFunc
  rw [if_neg (pow_ne_zero e hp.ne_zero), Nat.primeFactors_pow p (by omega), hp.primeFactors,
    Finset.prod_singleton, hp.factorization_pow, Finsupp.single_eq_same]

private lemma sum_divisors_gFunc {n : ℕ} (hn : 1 ≤ n) :
    ∑ d ∈ n.divisors, gFunc d = cConst ^ n.primeFactorsList.length := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases eq_or_lt_of_le hn with rfl | hn1
    · simp [gFunc]
    · let p := n.minFac
      have hp : p.Prime := Nat.minFac_prime (by omega)
      let e := n.factorization p
      have he : 1 ≤ e := (hp.dvd_iff_one_le_factorization (by omega)).mp (Nat.minFac_dvd n)
      let m := n / p ^ e
      have hpe_dvd : p ^ e ∣ n := Nat.ordProj_dvd n p
      have hnm : p ^ e * m = n := Nat.mul_div_cancel' hpe_dvd
      have hm_pos : 1 ≤ m := Nat.div_pos (Nat.le_of_dvd (by omega) hpe_dvd) (pow_pos hp.pos e)
      have hcop : (p ^ e).Coprime m := by
        refine Nat.Coprime.pow_left e ?_
        rw [hp.coprime_iff_not_dvd]
        intro hpm
        have hpe1 : p ^ (e + 1) ∣ n := by
          rcases hpm with ⟨q, hq⟩
          refine ⟨q, ?_⟩
          rw [← hnm, hq, pow_succ]
          ring
        have hle := (hp.pow_dvd_iff_le_factorization (by omega)).mp hpe1
        omega
      have hm_lt : m < n := by
        have hpe_gt1 : 1 < p ^ e := one_lt_pow₀ hp.one_lt (by omega)
        nlinarith
      have hdiv : ∑ d ∈ (p ^ e * m).divisors, gFunc d =
          (∑ d₁ ∈ (p ^ e).divisors, gFunc d₁) * (∑ d₂ ∈ m.divisors, gFunc d₂) := by
        rw [Finset.sum_mul_sum, ← Finset.sum_product']
        symm
        refine Finset.sum_bij (fun x _ => x.1 * x.2) ?_ ?_ ?_ ?_
        · intro x hx
          rw [Finset.mem_product] at hx
          exact Nat.mem_divisors.mpr ⟨mul_dvd_mul (Nat.dvd_of_mem_divisors hx.1)
            (Nat.dvd_of_mem_divisors hx.2), mul_ne_zero (pow_ne_zero e hp.ne_zero) (Nat.ne_of_gt hm_pos)⟩
        · intro x hx y hy hxy
          rw [Finset.mem_product] at hx hy
          have h1 : x.1 ∣ p ^ e := Nat.dvd_of_mem_divisors hx.1
          have h2 : x.2 ∣ m := Nat.dvd_of_mem_divisors hx.2
          have h3 : y.1 ∣ p ^ e := Nat.dvd_of_mem_divisors hy.1
          have h4 : y.2 ∣ m := Nat.dvd_of_mem_divisors hy.2
          have heq1 : x.1 = y.1 := Nat.dvd_antisymm
            (((hcop.coprime_dvd_left h1).coprime_dvd_right h4).dvd_of_dvd_mul_right (hxy ▸ dvd_mul_right x.1 x.2))
            (((hcop.coprime_dvd_left h3).coprime_dvd_right h2).dvd_of_dvd_mul_right (hxy.symm ▸ dvd_mul_right y.1 y.2))
          have hx1_pos : 0 < x.1 := Nat.pos_of_mem_divisors hx.1
          have heq2 : x.2 = y.2 := Nat.eq_of_mul_eq_mul_left hx1_pos (heq1 ▸ hxy)
          exact Prod.ext heq1 heq2
        · intro d hd
          have hdvd : d ∣ p ^ e * m := Nat.dvd_of_mem_divisors hd
          rcases Nat.dvd_mul.mp hdvd with ⟨a, b, ha, hb, rfl⟩
          exact ⟨(a, b), Finset.mem_product.mpr
            ⟨Nat.mem_divisors.mpr ⟨ha, pow_ne_zero e hp.ne_zero⟩,
             Nat.mem_divisors.mpr ⟨hb, Nat.ne_of_gt hm_pos⟩⟩, rfl⟩
        · intro x hx
          rw [Finset.mem_product] at hx
          have hx1 : x.1 ≠ 0 := (Nat.pos_of_mem_divisors hx.1).ne'
          have hx2 : x.2 ≠ 0 := (Nat.pos_of_mem_divisors hx.2).ne'
          exact (gFunc_mul_coprime hx1 hx2
            ((hcop.coprime_dvd_left (Nat.dvd_of_mem_divisors hx.1)).coprime_dvd_right
              (Nat.dvd_of_mem_divisors hx.2))).symm
      have hpe_sum : ∑ d₁ ∈ (p ^ e).divisors, gFunc d₁ = cConst ^ e := by
        rw [Nat.divisors_prime_pow hp, Finset.sum_map]
        have htel : ∀ r : ℕ, ∑ i ∈ Finset.range (r + 1), gFunc (p ^ i) = cConst ^ r := by
          intro r
          induction r with
          | zero => simp [gFunc]
          | succ r ihr =>
            rw [Finset.sum_range_succ, ihr, gFunc_prime_pow hp (by omega)]
            simp only [Nat.add_sub_cancel]
            ring
        simpa using htel e
      have hpe_len : (p ^ e).primeFactorsList.length = e := by
        induction e with
        | zero => simp
        | succ r ihr =>
          rw [pow_succ, (Nat.perm_primeFactorsList_mul (pow_ne_zero r hp.ne_zero) hp.ne_zero).length_eq,
            List.length_append, ihr, Nat.primeFactorsList_prime hp]
          simp
      have hlen : n.primeFactorsList.length = e + m.primeFactorsList.length := by
        rw [← hnm, (Nat.perm_primeFactorsList_mul (pow_ne_zero e hp.ne_zero) (Nat.ne_of_gt hm_pos)).length_eq,
          List.length_append, hpe_len]
      rw [← hnm, hdiv, hpe_sum, ih m hm_lt hm_pos, ← pow_add, ← hlen, hnm]

private lemma sum_gFunc_div_le (N : ℕ) :
    ∑ d ∈ Finset.Icc 1 N, gFunc d / (d : ℝ) ≤
      ∏ p ∈ (Finset.Icc 2 N).filter Nat.Prime, (1 + (cConst - 1) / ((p : ℝ) - cConst)) := by
  have hS : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) →
      ∀ D : Finset ℕ, (∀ d ∈ D, 1 ≤ d ∧ d.primeFactors ⊆ S) →
      ∑ d ∈ D, gFunc d / (d : ℝ) ≤ ∏ p ∈ S, (1 + (cConst - 1) / ((p : ℝ) - cConst)) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _ D hD
      simp only [Finset.prod_empty]
      have hsub : D ⊆ {1} := by
        intro d hd
        have ⟨hd1, hpf⟩ := hD d hd
        rw [Finset.mem_singleton]
        by_contra hne
        have hp := Nat.minFac_prime hne
        have hmem : d.minFac ∈ d.primeFactors :=
          Nat.mem_primeFactors.mpr ⟨hp, Nat.minFac_dvd d, by omega⟩
        exact absurd (hpf hmem) (Finset.notMem_empty _)
      calc ∑ d ∈ D, gFunc d / (d : ℝ)
          ≤ ∑ d ∈ ({1} : Finset ℕ), gFunc d / (d : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun d _ _ => div_nonneg (gFunc_nonneg d) (by positivity))
        _ = 1 := by simp [gFunc]
    | @insert p S hpS ih =>
      intro hPS D hD
      have hp : p.Prime := hPS p (Finset.mem_insert_self p S)
      have hS' : ∀ q ∈ S, q.Prime := fun q hq => hPS q (Finset.mem_insert_of_mem hq)
      rw [Finset.prod_insert hpS]
      let K := D.sup (fun d => d.factorization p)
      have hsplit : ∑ d ∈ D, gFunc d / (d : ℝ) =
          ∑ e ∈ Finset.range (K + 1),
            ∑ d ∈ D.filter (fun d => d.factorization p = e), gFunc d / (d : ℝ) := by
        rw [← Finset.sum_biUnion]
        · refine Finset.sum_congr ?_ (fun _ _ => rfl)
          ext d; simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
          constructor
          · intro hd
            exact ⟨d.factorization p, Nat.lt_succ_of_le (Finset.le_sup (f := fun d => d.factorization p) hd), hd, rfl⟩
          · rintro ⟨_, _, hd, _⟩; exact hd
        · intro e₁ _ e₂ _ hne
          change Disjoint _ _
          rw [Finset.disjoint_filter]
          intro d _ h1 h2; exact hne (h1.symm.trans h2)
      rw [hsplit]
      have hterm : ∀ e ∈ Finset.range (K + 1),
          ∑ d ∈ D.filter (fun d => d.factorization p = e), gFunc d / (d : ℝ) ≤
          (gFunc (p ^ e) / ((p ^ e : ℕ) : ℝ)) *
            ∏ q ∈ S, (1 + (cConst - 1) / ((q : ℝ) - cConst)) := by
        intro e _
        let De := D.filter (fun d => d.factorization p = e)
        let M := De.image (fun d => d / p ^ e)
        have hM_prop : ∀ m ∈ M, 1 ≤ m ∧ m.primeFactors ⊆ S := by
          intro m hm
          rcases Finset.mem_image.mp hm with ⟨d, hd, rfl⟩
          rw [Finset.mem_filter] at hd
          have ⟨hd1, hpf⟩ := hD d hd.1
          have hpe_dvd : p ^ e ∣ d := (hp.pow_dvd_iff_le_factorization (by omega)).mpr hd.2.ge
          have hm1 : 1 ≤ d / p ^ e :=
            Nat.div_pos (Nat.le_of_dvd (by omega) hpe_dvd) (pow_pos hp.pos e)
          refine ⟨hm1, fun q hq => ?_⟩
          have hqd : q ∈ d.primeFactors := by
            rw [Nat.mem_primeFactors] at hq ⊢
            exact ⟨hq.1, dvd_trans hq.2.1 (Nat.div_dvd_of_dvd hpe_dvd), by omega⟩
          have hq_mem := hpf hqd
          rw [Finset.mem_insert] at hq_mem
          rcases hq_mem with hqp | hqS
          · exfalso
            have hq_dvd : p ∣ d / p ^ e := hqp ▸ (Nat.mem_primeFactors.mp hq).2.1
            rcases hq_dvd with ⟨t, ht⟩
            have hpe1 : p ^ (e + 1) ∣ d := by
              refine ⟨t, ?_⟩
              have hmul := Nat.mul_div_cancel' hpe_dvd
              rw [ht] at hmul; rw [pow_succ]; linarith
            have := (hp.pow_dvd_iff_le_factorization (by omega)).mp hpe1
            omega
          · exact hqS
        have hsum_eq : ∑ d ∈ De, gFunc d / (d : ℝ) =
            (gFunc (p ^ e) / ((p ^ e : ℕ) : ℝ)) * ∑ m ∈ M, gFunc m / (m : ℝ) := by
          rw [Finset.mul_sum]
          symm
          refine Finset.sum_bij (fun m _ => p ^ e * m) ?_ ?_ ?_ ?_
          · intro m hm
            rcases Finset.mem_image.mp hm with ⟨d, hd, rfl⟩
            have hd' := Finset.mem_filter.mp hd
            have ⟨hd1, _⟩ := hD d hd'.1
            have hpe_dvd : p ^ e ∣ d := (hp.pow_dvd_iff_le_factorization (by omega)).mpr hd'.2.ge
            rwa [Nat.mul_div_cancel' hpe_dvd]
          · intro m₁ _ m₂ _ h
            exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos e) h
          · intro d hd
            have hd' := Finset.mem_filter.mp hd
            have ⟨hd1, _⟩ := hD d hd'.1
            have hpe_dvd : p ^ e ∣ d := (hp.pow_dvd_iff_le_factorization (by omega)).mpr hd'.2.ge
            exact ⟨d / p ^ e, Finset.mem_image.mpr ⟨d, hd, rfl⟩, Nat.mul_div_cancel' hpe_dvd⟩
          · intro m hm
            have ⟨hm1, hmpf⟩ := hM_prop m hm
            have hcop : (p ^ e).Coprime m := by
              refine Nat.Coprime.pow_left e ?_
              rw [hp.coprime_iff_not_dvd]
              intro hpm
              exact hpS (hmpf (Nat.mem_primeFactors.mpr ⟨hp, hpm, by omega⟩))
            rw [gFunc_mul_coprime (pow_ne_zero e hp.ne_zero) (by omega) hcop, Nat.cast_mul]
            ring
        rw [hsum_eq]
        exact mul_le_mul_of_nonneg_left (ih hS' M hM_prop)
          (div_nonneg (gFunc_nonneg _) (by positivity))
      calc ∑ e ∈ Finset.range (K + 1),
              ∑ d ∈ D.filter (fun d => d.factorization p = e), gFunc d / (d : ℝ)
          ≤ ∑ e ∈ Finset.range (K + 1),
              (gFunc (p ^ e) / ((p ^ e : ℕ) : ℝ)) *
                ∏ q ∈ S, (1 + (cConst - 1) / ((q : ℝ) - cConst)) :=
            Finset.sum_le_sum hterm
        _ = (∑ e ∈ Finset.range (K + 1), gFunc (p ^ e) / ((p ^ e : ℕ) : ℝ)) *
              ∏ q ∈ S, (1 + (cConst - 1) / ((q : ℝ) - cConst)) := (Finset.sum_mul _ _ _).symm
        _ ≤ (1 + (cConst - 1) / ((p : ℝ) - cConst)) *
              ∏ q ∈ S, (1 + (cConst - 1) / ((q : ℝ) - cConst)) := by
            have hprod_nn : 0 ≤ ∏ q ∈ S, (1 + (cConst - 1) / ((q : ℝ) - cConst)) := by
              refine Finset.prod_nonneg (fun q hq => ?_)
              have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast (hS' q hq).two_le
              have hc1 : (0 : ℝ) ≤ cConst - 1 := by unfold cConst; norm_num
              have hden : (0 : ℝ) < (q : ℝ) - cConst := by unfold cConst; linarith
              positivity
            refine mul_le_mul_of_nonneg_right ?_ hprod_nn
            have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
            have hr_pos : (0 : ℝ) < cConst / (p : ℝ) := by unfold cConst; positivity
            have hr_lt1 : cConst / (p : ℝ) < 1 := by
              rw [div_lt_one (by linarith)]
              unfold cConst; linarith
            have hg1 : gFunc 1 = 1 := by simp [gFunc]
            rw [Finset.sum_range_succ', pow_zero, Nat.cast_one, div_one, hg1]
            have hgeom : ∑ k ∈ Finset.range K, gFunc (p ^ (k + 1)) / ((p ^ (k + 1) : ℕ) : ℝ) =
                ((cConst - 1) / (p : ℝ)) * ∑ k ∈ Finset.range K, (cConst / (p : ℝ)) ^ k := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl (fun k _ => ?_)
              rw [gFunc_prime_pow hp (by omega), Nat.add_sub_cancel, Nat.cast_pow, pow_succ', div_pow]
              ring
            rw [hgeom, geom_sum_eq (ne_of_lt hr_lt1)]
            have hnum : (cConst / (p : ℝ)) ^ K - 1 ≤ 0 := by
              have : (cConst / (p : ℝ)) ^ K ≤ 1 := pow_le_one₀ hr_pos.le hr_lt1.le
              linarith
            have hquot : ((cConst / (p : ℝ)) ^ K - 1) / (cConst / (p : ℝ) - 1) ≤
                1 / (1 - cConst / (p : ℝ)) := by
              have hden_pos : 0 < 1 - cConst / (p : ℝ) := by linarith
              rw [show ((cConst / (p : ℝ)) ^ K - 1) / (cConst / (p : ℝ) - 1) =
                  (1 - (cConst / (p : ℝ)) ^ K) / (1 - cConst / (p : ℝ)) by
                rw [← neg_div_neg_eq, neg_sub, neg_sub]]
              refine div_le_div_of_nonneg_right ?_ hden_pos.le
              have : 0 ≤ (cConst / (p : ℝ)) ^ K := by positivity
              linarith
            have hmul := mul_le_mul_of_nonneg_left hquot (show 0 ≤ (cConst - 1) / (p : ℝ) by
              unfold cConst; positivity)
            have hsimp : (cConst - 1) / (p : ℝ) * (1 / (1 - cConst / (p : ℝ))) =
                (cConst - 1) / ((p : ℝ) - cConst) := by
              have hp0 : (p : ℝ) ≠ 0 := by linarith
              have hpc : (p : ℝ) - cConst ≠ 0 := by unfold cConst; linarith
              field_simp [hp0, hpc]
            linarith
  refine hS ((Finset.Icc 2 N).filter Nat.Prime) (fun p hp => (Finset.mem_filter.mp hp).2)
    (Finset.Icc 1 N) (fun d hd => ?_)
  rw [Finset.mem_Icc] at hd
  refine ⟨hd.1, fun p hp => ?_⟩
  rw [Finset.mem_filter, Finset.mem_Icc]
  have hp' := Nat.mem_primeFactors.mp hp
  exact ⟨⟨hp'.1.two_le, le_trans (Nat.le_of_dvd (by omega) hp'.2.1) hd.2⟩, hp'.1⟩

private lemma euler_prod_le {N : ℕ} (hN : 3 ≤ N) :
    ∏ p ∈ (Finset.Icc 2 N).filter Nat.Prime, (1 + (cConst - 1) / ((p : ℝ) - cConst)) ≤
      Real.exp (2 + (1 / 40 : ℝ) * (Real.log 4 * (Real.log (Real.log (N : ℝ)) + 5))) := by
  have h1 : ∏ p ∈ (Finset.Icc 2 N).filter Nat.Prime, (1 + (cConst - 1) / ((p : ℝ) - cConst)) ≤
      ∏ p ∈ (Finset.Icc 2 N).filter Nat.Prime, Real.exp ((cConst - 1) / ((p : ℝ) - cConst)) := by
    refine Finset.prod_le_prod (fun p hp => ?_) (fun p _ => by rw [add_comm]; exact Real.add_one_le_exp _)
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.mp hp).2.two_le
    have hden : (0 : ℝ) < (p : ℝ) - cConst := by unfold cConst; linarith
    have hc1 : (0 : ℝ) ≤ cConst - 1 := by unfold cConst; norm_num
    positivity
  rw [← Real.exp_sum] at h1
  refine le_trans h1 (Real.exp_le_exp.mpr ?_)
  have hterm : ∀ p ∈ (Finset.Icc 2 N).filter Nat.Prime,
      (cConst - 1) / ((p : ℝ) - cConst) ≤ (1 / 40 : ℝ) * (1 / (p : ℝ)) + 1 / ((p : ℝ) ^ 2) := by
    intro p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.mp hp).2.two_le
    unfold cConst
    have hden : (0 : ℝ) < (p : ℝ) - 41 / 40 := by linarith
    have hp_pos : (0 : ℝ) < p := by linarith
    have hdiff : ((1 / 40 : ℝ) * (1 / (p : ℝ)) + 1 / (p : ℝ) ^ 2) - (41 / 40 - 1) / ((p : ℝ) - 41 / 40) =
        (1559 * (p : ℝ) - 1640) / (1600 * (p : ℝ) ^ 2 * ((p : ℝ) - 41 / 40)) := by
      have hmul_ne : 1600 * (p : ℝ) ^ 2 * ((p : ℝ) - 41 / 40) ≠ 0 := by positivity
      apply mul_right_cancel₀ hmul_ne
      rw [div_mul_cancel₀ _ hmul_ne]
      have h1 : (1 / 40 : ℝ) * (1 / (p : ℝ)) * (1600 * (p : ℝ) ^ 2 * ((p : ℝ) - 41 / 40)) =
          40 * (p : ℝ) * ((p : ℝ) - 41 / 40) := by field_simp [ne_of_gt hp_pos]; ring
      have h2 : (1 / (p : ℝ) ^ 2) * (1600 * (p : ℝ) ^ 2 * ((p : ℝ) - 41 / 40)) =
          1600 * ((p : ℝ) - 41 / 40) := by field_simp [ne_of_gt hp_pos]
      have h3 : (41 / 40 - 1) / ((p : ℝ) - 41 / 40) * (1600 * (p : ℝ) ^ 2 * ((p : ℝ) - 41 / 40)) =
          40 * (p : ℝ) ^ 2 := by
        rw [show (1600 * (p : ℝ) ^ 2 * ((p : ℝ) - 41 / 40)) =
            ((p : ℝ) - 41 / 40) * (1600 * (p : ℝ) ^ 2) by ring,
          ← mul_assoc, div_mul_cancel₀ _ (ne_of_gt hden)]
        ring
      rw [sub_mul, add_mul, h1, h2, h3]
      ring
    have hnum : 0 ≤ 1559 * (p : ℝ) - 1640 := by linarith
    have hnn : 0 ≤ (1559 * (p : ℝ) - 1640) / (1600 * (p : ℝ) ^ 2 * ((p : ℝ) - 41 / 40)) := by positivity
    linarith
  have hsum_sq : ∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ^ 2 ≤ 2 := by
    have hsub : (Finset.Icc 2 N).filter Nat.Prime ⊆ Finset.Icc 2 N := Finset.filter_subset _ _
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun m _ _ => div_nonneg zero_le_one (sq_nonneg (m : ℝ)))
    have h2 : ∑ m ∈ Finset.Icc 2 N, (1 : ℝ) / (m : ℝ) ^ 2 ≤
        ∑ m ∈ Finset.Icc 2 N, (1 / ((m : ℝ) - 1) - 1 / (m : ℝ)) := by
      refine Finset.sum_le_sum (fun m hm => ?_)
      have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast (Finset.mem_Icc.mp hm).1
      have hdiff : 1 / ((m : ℝ) - 1) - 1 / (m : ℝ) - 1 / (m : ℝ) ^ 2 =
          1 / ((m : ℝ) ^ 2 * ((m : ℝ) - 1)) := by
        have hm0 : (m : ℝ) ≠ 0 := by linarith
        have hm1 : (m : ℝ) - 1 ≠ 0 := by linarith
        field_simp [hm0, hm1]; ring
      have hnn : 0 ≤ 1 / ((m : ℝ) ^ 2 * ((m : ℝ) - 1)) := by
        have : (0 : ℝ) < (m : ℝ) - 1 := by linarith
        positivity
      linarith
    have htel : ∀ M : ℕ, 2 ≤ M →
        ∑ m ∈ Finset.Icc 2 M, (1 / ((m : ℝ) - 1) - 1 / (m : ℝ)) = 1 - 1 / (M : ℝ) := by
      intro M hM
      induction M with
      | zero => omega
      | succ M ih =>
        rcases eq_or_lt_of_le hM with hEq | hLt
        · have hM1 : M = 1 := by omega
          subst hM1; norm_num
        · rw [Finset.sum_Icc_succ_top (by omega), ih (by omega)]
          push_cast; ring
    rw [htel N (by omega)] at h2
    have hnn : (0 : ℝ) ≤ 1 / (N : ℝ) := by positivity
    linarith
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have hpr := sum_inv_primes_le hN
  linarith

private lemma sum_c_pow_Omega_le {N : ℕ} (hN : 3 ≤ N) :
    ∑ n ∈ Finset.Icc 1 N, cConst ^ n.primeFactorsList.length ≤
      (N : ℝ) * Real.exp (2 + (1 / 40 : ℝ) * (Real.log 4 * (Real.log (Real.log (N : ℝ)) + 5))) := by
  have h1 : ∑ n ∈ Finset.Icc 1 N, cConst ^ n.primeFactorsList.length =
      ∑ d ∈ Finset.Icc 1 N, gFunc d * (((Finset.Icc 1 N).filter (fun n => d ∣ n)).card : ℝ) := by
    have hconv : ∑ n ∈ Finset.Icc 1 N, cConst ^ n.primeFactorsList.length =
        ∑ n ∈ Finset.Icc 1 N, ∑ d ∈ Finset.Icc 1 N, if d ∣ n then gFunc d else 0 := by
      refine Finset.sum_congr rfl (fun n hn => ?_)
      rw [Finset.mem_Icc] at hn
      rw [← sum_divisors_gFunc hn.1, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext d
      simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨hdn, hn0⟩
        exact ⟨⟨Nat.pos_of_dvd_of_pos hdn (by omega), le_trans (Nat.le_of_dvd (by omega) hdn) hn.2⟩, hdn⟩
      · rintro ⟨_, hdn⟩
        exact ⟨hdn, by omega⟩
    rw [hconv, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun d _ => ?_)
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [h1]
  have h2 : ∑ d ∈ Finset.Icc 1 N, gFunc d * (((Finset.Icc 1 N).filter (fun n => d ∣ n)).card : ℝ) ≤
      (N : ℝ) * ∑ d ∈ Finset.Icc 1 N, gFunc d / (d : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun d hd => ?_)
    rw [Finset.mem_Icc] at hd
    rw [card_filter_dvd_Icc d N hd.1]
    have hdiv := nat_div_cast_le N d
    have hmul := mul_le_mul_of_nonneg_left hdiv (gFunc_nonneg d)
    linarith [show gFunc d * ((N : ℝ) / (d : ℝ)) = (N : ℝ) * (gFunc d / (d : ℝ)) by ring]
  exact le_trans h2 (mul_le_mul_of_nonneg_left
    (le_trans (sum_gFunc_div_le N) (euler_prod_le hN)) (by positivity))

private lemma card_divisors_le_two_pow_Omega {n : ℕ} (hn : 1 ≤ n) :
    n.divisors.card ≤ 2 ^ n.primeFactorsList.length := by
  have h1 : ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → (a * b).divisors.card ≤ a.divisors.card * b.divisors.card := by
    intro a b ha hb
    have hsub : (a * b).divisors ⊆ (a.divisors ×ˢ b.divisors).image (fun p => p.1 * p.2) := by
      intro d hd
      have hdvd : d ∣ a * b := Nat.dvd_of_mem_divisors hd
      rcases Nat.dvd_mul.mp hdvd with ⟨d₁, d₂, hd₁, hd₂, rfl⟩
      exact Finset.mem_image.mpr ⟨(d₁, d₂), Finset.mem_product.mpr
        ⟨Nat.mem_divisors.mpr ⟨hd₁, by omega⟩, Nat.mem_divisors.mpr ⟨hd₂, by omega⟩⟩, rfl⟩
    calc (a * b).divisors.card ≤ ((a.divisors ×ˢ b.divisors).image (fun p => p.1 * p.2)).card :=
          Finset.card_le_card hsub
      _ ≤ (a.divisors ×ˢ b.divisors).card := Finset.card_image_le
      _ = a.divisors.card * b.divisors.card := Finset.card_product _ _
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases eq_or_lt_of_le hn with rfl | hn1
    · simp
    · let p := n.minFac
      have hp : p.Prime := Nat.minFac_prime (by omega)
      let m := n / p
      have hpm : p * m = n := Nat.mul_div_cancel' (Nat.minFac_dvd n)
      have hm1 : 1 ≤ m := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.minFac_dvd n)) hp.pos
      have hmlt : m < n := by
        have hp2 : 2 ≤ p := hp.two_le
        nlinarith
      have hlen : n.primeFactorsList.length = 1 + m.primeFactorsList.length := by
        rw [← hpm, (Nat.perm_primeFactorsList_mul hp.ne_zero (Nat.ne_of_gt hm1)).length_eq,
          List.length_append, Nat.primeFactorsList_prime hp]
        simp
      have hp_card : p.divisors.card = 2 := by
        rw [hp.divisors, Finset.card_pair hp.ne_one.symm]
      calc n.divisors.card = (p * m).divisors.card := by rw [hpm]
        _ ≤ p.divisors.card * m.divisors.card := h1 p m hp.one_le hm1
        _ = 2 * m.divisors.card := by rw [hp_card]
        _ ≤ 2 * 2 ^ m.primeFactorsList.length := Nat.mul_le_mul_left 2 (ih m hmlt hm1)
        _ = 2 ^ (1 + m.primeFactorsList.length) := by rw [pow_add, pow_one]
        _ = 2 ^ n.primeFactorsList.length := by rw [hlen]

private lemma log_le_digits_length {n : ℕ} (hn : 1 ≤ n) :
    Real.log (n : ℝ) ≤ ((Nat.digits 2 n).length : ℝ) * Real.log 2 := by
  have hlt : n < 2 ^ (Nat.digits 2 n).length := Nat.lt_base_pow_length_digits (by norm_num)
  have hle : (n : ℝ) ≤ (2 : ℝ) ^ (Nat.digits 2 n).length := by exact_mod_cast hlt.le
  calc Real.log (n : ℝ) ≤ Real.log ((2 : ℝ) ^ (Nat.digits 2 n).length) :=
        Real.log_le_log (Nat.cast_pos.mpr hn) hle
    _ = ((Nat.digits 2 n).length : ℝ) * Real.log 2 := by rw [Real.log_pow]

lemma qualifying_density_le :
    ∃ C δ : ℝ, 0 < δ ∧
      ∀ N : ℕ, 16 ≤ N →
        ((OMA.S_oeis_a346695.qualifyingUpTo N).card : ℝ) / (N : ℝ) ≤
          1 / Real.sqrt (N : ℝ) + C * (Real.log (N : ℝ)) ^ (-δ) := by
  let α : ℝ := Real.log cConst / Real.log 2
  let β : ℝ := (1 / 40 : ℝ) * Real.log 4
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogc_ge : (1 / 41 : ℝ) ≤ Real.log cConst := by
    have h := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < cConst by unfold cConst; norm_num)
    unfold cConst at h ⊢
    linarith
  have hα_pos : 0 < α := div_pos (by linarith) hlog2_pos
  have hδ_pos : 0 < α - β := by
    have hlog2_lt : Real.log 2 < 0.6932 := lt_trans Real.log_two_lt_d9 (by norm_num)
    have hlog4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
    have hβ : β * Real.log 2 < 1 / 41 := by
      simp only [β, hlog4]
      nlinarith
    have hα : 1 / 41 ≤ α * Real.log 2 := by
      simp only [α]
      rw [div_mul_cancel₀ _ (ne_of_gt hlog2_pos)]
      exact hlogc_ge
    have : β * Real.log 2 < α * Real.log 2 := lt_of_lt_of_le hβ hα
    nlinarith
  let C : ℝ := Real.exp (2 + (5 / 40 : ℝ) * Real.log 4) * (2 * Real.log 2) ^ α
  refine ⟨C, α - β, hδ_pos, fun N hN => ?_⟩
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  let Q := OMA.S_oeis_a346695.qualifyingUpTo N
  let Q1 := Q.filter (fun n => n ≤ Nat.sqrt N)
  let Q2 := Q.filter (fun n => Nat.sqrt N < n)
  have hQ_split : Q.card ≤ Q1.card + Q2.card := by
    have hsub : Q ⊆ Q1 ∪ Q2 := by
      intro n hn
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      by_cases h : n ≤ Nat.sqrt N
      · exact Or.inl ⟨hn, h⟩
      · exact Or.inr ⟨hn, by omega⟩
    exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
  have hQ1 : (Q1.card : ℝ) / (N : ℝ) ≤ 1 / Real.sqrt (N : ℝ) := by
    have hsub : Q1 ⊆ Finset.Icc 1 (Nat.sqrt N) := by
      intro n hn
      rw [Finset.mem_filter] at hn
      unfold Q OMA.S_oeis_a346695.qualifyingUpTo at hn
      rw [Finset.mem_filter, Finset.mem_Icc] at hn
      exact Finset.mem_Icc.mpr ⟨hn.1.1.1, hn.2⟩
    have hc : Q1.card ≤ Nat.sqrt N := by
      have h := Finset.card_le_card hsub
      simp only [Nat.card_Icc, add_tsub_cancel_right] at h
      exact h
    have hsq : (Nat.sqrt N : ℝ) ≤ Real.sqrt (N : ℝ) := by
      rw [Real.le_sqrt (by positivity) hN_pos.le, sq]
      exact_mod_cast Nat.sqrt_le N
    calc (Q1.card : ℝ) / (N : ℝ) ≤ (Nat.sqrt N : ℝ) / (N : ℝ) :=
          div_le_div_of_nonneg_right (by exact_mod_cast hc) hN_pos.le
      _ ≤ Real.sqrt (N : ℝ) / (N : ℝ) := div_le_div_of_nonneg_right hsq hN_pos.le
      _ = 1 / Real.sqrt (N : ℝ) := by
          have hsq_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hN_pos
          field_simp [ne_of_gt hsq_pos]
          rw [Real.sq_sqrt hN_pos.le]
  have hQ2 : (Q2.card : ℝ) / (N : ℝ) ≤ C * (Real.log (N : ℝ)) ^ (-(α - β)) := by
    have hlower : ∀ n ∈ Q2,
        (Real.log (N : ℝ) / (2 * Real.log 2)) ^ α ≤ cConst ^ n.primeFactorsList.length := by
      intro n hn
      rw [Finset.mem_filter] at hn
      unfold Q OMA.S_oeis_a346695.qualifyingUpTo at hn
      rw [Finset.mem_filter, Finset.mem_Icc] at hn
      have hn_ge_sqrt : Real.sqrt (N : ℝ) ≤ (n : ℝ) := by
        have hlt : N < n * n := by
          have h1 : Nat.sqrt N + 1 ≤ n := hn.2
          have h2 : N < (Nat.sqrt N + 1) * (Nat.sqrt N + 1) := Nat.lt_succ_sqrt N
          exact lt_of_lt_of_le h2 (Nat.mul_le_mul h1 h1)
        rw [Real.sqrt_le_left (by positivity), sq]
        exact_mod_cast hlt.le
      have hlogn : Real.log (N : ℝ) / 2 ≤ Real.log (n : ℝ) := by
        have h := Real.log_le_log (Real.sqrt_pos.mpr hN_pos) hn_ge_sqrt
        rw [Real.log_sqrt hN_pos.le] at h
        exact h
      have hdig : Real.log (N : ℝ) / (2 * Real.log 2) ≤ (2 : ℝ) ^ n.primeFactorsList.length := by
        have h1 : Real.log (n : ℝ) / Real.log 2 ≤ ((Nat.digits 2 n).length : ℝ) := by
          rw [div_le_iff₀ hlog2_pos]
          exact log_le_digits_length hn.1.1.1
        have h2 : ((Nat.digits 2 n).length : ℝ) ≤ (n.divisors.card : ℝ) := by exact_mod_cast hn.1.2.le
        have h3 : (n.divisors.card : ℝ) ≤ (2 : ℝ) ^ n.primeFactorsList.length := by
          exact_mod_cast card_divisors_le_two_pow_Omega hn.1.1.1
        have h4 : Real.log (N : ℝ) / (2 * Real.log 2) ≤ Real.log (n : ℝ) / Real.log 2 := by
          rw [show Real.log (N : ℝ) / (2 * Real.log 2) = (Real.log (N : ℝ) / 2) / Real.log 2 by ring]
          exact div_le_div_of_nonneg_right hlogn hlog2_pos.le
        linarith
      have hrpow := Real.rpow_le_rpow (by positivity) hdig hα_pos.le
      have htwo_rpow : ((2 : ℝ) ^ n.primeFactorsList.length) ^ α = cConst ^ n.primeFactorsList.length := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm,
          Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
        congr 1
        simp only [α, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
        rw [mul_div_cancel₀ _ (ne_of_gt hlog2_pos), Real.exp_log (by unfold cConst; norm_num)]
      rwa [htwo_rpow] at hrpow
    have hsub : Q2 ⊆ Finset.Icc 1 N := by
      intro n hn
      rw [Finset.mem_filter] at hn
      unfold Q OMA.S_oeis_a346695.qualifyingUpTo at hn
      exact (Finset.mem_filter.mp hn.1).1
    have hmarkov : (Q2.card : ℝ) * (Real.log (N : ℝ) / (2 * Real.log 2)) ^ α ≤
        ∑ n ∈ Finset.Icc 1 N, cConst ^ n.primeFactorsList.length := by
      calc (Q2.card : ℝ) * (Real.log (N : ℝ) / (2 * Real.log 2)) ^ α
          = ∑ _n ∈ Q2, (Real.log (N : ℝ) / (2 * Real.log 2)) ^ α := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ n ∈ Q2, cConst ^ n.primeFactorsList.length := Finset.sum_le_sum hlower
        _ ≤ ∑ n ∈ Finset.Icc 1 N, cConst ^ n.primeFactorsList.length :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by unfold cConst; positivity)
    have hupper := sum_c_pow_Omega_le (show 3 ≤ N by omega)
    have hmean : (Q2.card : ℝ) * (Real.log (N : ℝ) / (2 * Real.log 2)) ^ α ≤
        (N : ℝ) * (Real.exp (2 + (5 / 40 : ℝ) * Real.log 4) * (Real.log (N : ℝ)) ^ β) := by
      have hexp : Real.exp (2 + (1 / 40 : ℝ) * (Real.log 4 * (Real.log (Real.log (N : ℝ)) + 5))) =
          Real.exp (2 + (5 / 40 : ℝ) * Real.log 4) * (Real.log (N : ℝ)) ^ β := by
        rw [Real.rpow_def_of_pos hlogN_pos, ← Real.exp_add]
        congr 1; simp only [β]; ring
      rw [← hexp]
      exact le_trans hmarkov hupper
    have hdiv_pow : (Real.log (N : ℝ) / (2 * Real.log 2)) ^ α =
        (Real.log (N : ℝ)) ^ α / (2 * Real.log 2) ^ α :=
      Real.div_rpow hlogN_pos.le (by positivity) α
    have hpos_den : 0 < (Real.log (N : ℝ) / (2 * Real.log 2)) ^ α := Real.rpow_pos_of_pos (by positivity) α
    rw [div_le_iff₀ hN_pos]
    have h1 := (le_div_iff₀ hpos_den).mpr hmean
    have hrw : (N : ℝ) * (Real.exp (2 + (5 / 40 : ℝ) * Real.log 4) * (Real.log (N : ℝ)) ^ β) /
        (Real.log (N : ℝ) / (2 * Real.log 2)) ^ α =
        C * (Real.log (N : ℝ)) ^ (-(α - β)) * (N : ℝ) := by
      rw [hdiv_pow]
      have hpow : (Real.log (N : ℝ)) ^ β / (Real.log (N : ℝ)) ^ α = (Real.log (N : ℝ)) ^ (-(α - β)) := by
        rw [← Real.rpow_sub hlogN_pos]; congr 1; ring
      have h2l_pos : 0 < (2 * Real.log 2) ^ α := Real.rpow_pos_of_pos (by positivity) α
      have hln_pos : 0 < (Real.log (N : ℝ)) ^ α := Real.rpow_pos_of_pos hlogN_pos α
      simp only [C]
      rw [← hpow]
      field_simp [ne_of_gt h2l_pos, ne_of_gt hln_pos]
    linarith
  have hQ_r : (Q.card : ℝ) ≤ (Q1.card : ℝ) + (Q2.card : ℝ) := by exact_mod_cast hQ_split
  have hdiv : (Q.card : ℝ) / (N : ℝ) ≤ (Q1.card : ℝ) / (N : ℝ) + (Q2.card : ℝ) / (N : ℝ) := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right hQ_r hN_pos.le
  exact le_trans hdiv (add_le_add hQ1 hQ2)

end OMA_oeis_a346695

theorem OMA.solution : type_of% @OMA.S_oeis_a346695.main := by
  obtain ⟨C, δ, hδ, hbound⟩ := OMA_oeis_a346695.qualifying_density_le
  have hsqrt : Tendsto (fun N : ℕ => 1 / Real.sqrt (N : ℝ)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun N : ℕ => Real.sqrt (N : ℝ)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
    simpa [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp h1
  have hlog : Tendsto (fun N : ℕ => C * (Real.log (N : ℝ)) ^ (-δ)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have h2 : Tendsto (fun x : ℝ => x ^ (-δ)) atTop (𝓝 0) :=
      tendsto_rpow_neg_atTop hδ
    simpa using (h2.comp h1).const_mul C
  have hhi : Tendsto (fun N : ℕ => 1 / Real.sqrt (N : ℝ) + C * (Real.log (N : ℝ)) ^ (-δ))
      atTop (𝓝 0) := by
    simpa using hsqrt.add hlog
  refine squeeze_zero' ?_ ?_ hhi
  · exact Eventually.of_forall (fun N => by positivity)
  · filter_upwards [eventually_ge_atTop 16] with N hN
    exact hbound N hN
