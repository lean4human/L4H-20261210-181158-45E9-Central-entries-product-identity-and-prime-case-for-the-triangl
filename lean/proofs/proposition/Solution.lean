import Target

open Finset

private theorem last_factor_removed (n : ℕ) :
    B119619 (n + 1) = ∏ k ∈ Icc 1 n, ((k : ℝ) / (Nat.gcd k (n + 1) : ℝ)) := by
  unfold B119619
  rw [prod_Icc_succ_top (by omega)]
  simp [Nat.gcd_self, show (n + 1 : ℝ) ≠ 0 by positivity]

private theorem reflected_product (n : ℕ) :
    (∏ k ∈ Icc 1 n, ((n + 1 - k : ℕ) : ℝ)) = ∏ k ∈ Icc 1 n, (k : ℝ) := by
  refine prod_bij (fun k _ => n + 1 - k) ?_ ?_ ?_ ?_
  · intro k hk
    have := mem_Icc.mp hk
    exact mem_Icc.mpr (by omega)
  · intro k hk l hl hkl
    have := mem_Icc.mp hk
    have := mem_Icc.mp hl
    omega
  · intro k hk
    have := mem_Icc.mp hk
    exact ⟨n + 1 - k, mem_Icc.mpr (by omega), by omega⟩
  · intro _ _
    rfl

private theorem cast_triangle_entry (n k : ℕ) (hk : k ∈ Icc 1 n) :
    (X322550 n k : ℝ) =
      (((n + 1 - k : ℕ) : ℝ) ^ 2 * (k : ℝ)) / ((Nat.gcd k (n + 1) : ℝ) ^ 3) := by
  have hk' := mem_Icc.mp hk
  have hkpos : 0 < k := by omega
  let d := Nat.gcd (n + 1 - k) k
  have hd : 0 < d := Nat.gcd_pos_of_pos_right _ hkpos
  have hdvd : d ^ 3 ∣ (n + 1 - k) ^ 2 * k := by
    rw [show d ^ 3 = d ^ 2 * d from rfl]
    exact mul_dvd_mul (pow_dvd_pow_of_dvd (Nat.gcd_dvd_left _ _) 2) (Nat.gcd_dvd_right _ _)
  unfold X322550
  change ((((n + 1 - k) ^ 2 * k / d ^ 3 : ℕ) : ℝ)) = _
  have hdcast : (d : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hd)
  rw [Nat.cast_div hdvd (by simpa only [Nat.cast_pow] using pow_ne_zero 3 hdcast)]
  push_cast
  have hg : d = Nat.gcd k (n + 1) := by
    dsimp [d]
    rw [Nat.gcd_sub_self_left (by omega), Nat.gcd_comm]
  rw [hg]

private theorem row_product_identity (n : ℕ) :
    (∏ k ∈ Icc 1 n, ((X322550 n k : ℝ) ^ ((1 : ℝ) / 3))) = B119619 (n + 1) := by
  apply (show Function.Injective (fun x : ℝ => x ^ (3 : ℕ)) from
    (show Odd (3 : ℕ) by decide).pow_injective)
  simp only
  rw [← prod_pow]
  have hc (x : ℝ) (hx : 0 ≤ x) : (x ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) = x := by
    rw [← Real.rpow_mul_natCast hx]
    norm_num
  simp only [hc _ (Nat.cast_nonneg _)]
  rw [last_factor_removed]
  calc
    _ = ∏ k ∈ Icc 1 n,
      (((n + 1 - k : ℕ) : ℝ) ^ 2 * (k : ℝ)) / ((Nat.gcd k (n + 1) : ℝ) ^ 3) :=
      prod_congr rfl (cast_triangle_entry n)
    _ = _ := by
      rw [prod_div_distrib, prod_mul_distrib, prod_pow, prod_pow, reflected_product, prod_div_distrib]
      ring

private theorem prime_product (p : ℕ) (hp : p.Prime) :
    B119619 p = ((p - 1).factorial : ℝ) := by
  have hp1 : 1 ≤ p := hp.pos
  have hs : p - 1 + 1 = p := by omega
  have hd (k : ℕ) (hk : k ∈ Icc 1 (p - 1)) : Nat.gcd k p = 1 := by
    have hmem := mem_Icc.mp hk
    have hkn : ¬ p ∣ k := fun h => by
      have := Nat.le_of_dvd (show 0 < k by omega) h
      omega
    rw [Nat.gcd_comm]
    exact (hp.coprime_iff_not_dvd.mpr hkn).gcd_eq_one
  rw [← hs, last_factor_removed, hs]
  calc
    _ = ∏ k ∈ Icc 1 (p - 1), (k : ℝ) := prod_congr rfl (fun k hk => by simp [hd k hk])
    _ = _ := by
      rw [Nat.factorial_eq_prod_range_add_one, Nat.cast_prod]
      refine prod_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
      · intro k hk
        have := mem_Icc.mp hk
        exact mem_range.mpr (by omega)
      · intro k hk l hl hkl
        have := mem_Icc.mp hk
        have := mem_Icc.mp hl
        omega
      · intro k hk
        have := mem_range.mp hk
        exact ⟨k + 1, mem_Icc.mpr (by omega), by omega⟩
      · intro k hk
        have := mem_Icc.mp hk
        rw [show k - 1 + 1 = k by omega]

theorem wishpool_solution : wishpool_target_prop := by
  refine ⟨?_, fun n _ => row_product_identity n, prime_product⟩
  intro m hm
  have hm' : 2 * m - 1 + 1 - m = m := by omega
  rw [X322550, hm', Nat.gcd_self, ← pow_succ]
  exact Nat.div_self (by positivity)
