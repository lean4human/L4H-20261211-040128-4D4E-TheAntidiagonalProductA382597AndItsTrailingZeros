import Target

/-!
The antidiagonal product `antiProd n = Q_n` of the row-serpentine matrix (A382597).

* Factor form: the `i`-th antidiagonal entry is `(n - 1) i + 1` for odd `i` and
  `(n + 1) i - n` for even `i`; splitting the product by parity gives the formula.
* Trailing zero: `10 ∣ Q_n` iff `2 ∣ Q_n` and `5 ∣ Q_n`.
  - For odd `n` every factor is odd, so `2 ∤ Q_n`.
  - For even `n ≥ 1` the factor at `i = 1` equals `n`, so `2 ∣ Q_n`, and one of the
    factors at `i ∈ {1, 3, 4, 7, 8}` (chosen by `n mod 10`) is divisible by `5`
    as soon as that index is at most `n`; this fails only for `n = 2, 6`.
  - `Q_0 = 1`, `Q_2 = 8` and `Q_6 = 15814656` are checked directly.
-/

/-- The `i`-th antidiagonal entry in closed form. -/
def a382597_F (n i : ℕ) : ℤ := if i % 2 = 1 then ((n : ℤ) - 1) * i + 1 else ((n : ℤ) + 1) * i - n

lemma a382597_serp_eq_F (n i : ℕ) (hi : i ∈ Finset.Icc 1 n) : serpEntry n i (n + 1 - i) = a382597_F n i := by
  rw [Finset.mem_Icc] at hi
  have hc : ((n + 1 - i : ℕ) : ℤ) = (n : ℤ) + 1 - i := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  unfold serpEntry a382597_F
  split_ifs <;> rw [hc] <;> ring

lemma a382597_antiProd_eq (n : ℕ) : antiProd n = ∏ i ∈ Finset.Icc 1 n, a382597_F n i :=
  Finset.prod_congr rfl (fun i hi => a382597_serp_eq_F n i hi)

lemma a382597_part_one (n : ℕ) : antiProd n =
    (∏ i ∈ (Finset.Icc 1 n).filter (fun i => i % 2 = 1), (((n : ℤ) - 1) * i + 1)) *
    (∏ i ∈ (Finset.Icc 1 n).filter (fun i => i % 2 = 0), (((n : ℤ) + 1) * i - n)) := by
  rw [a382597_antiProd_eq]
  unfold a382597_F
  rw [Finset.prod_ite]
  congr 1
  apply Finset.prod_congr _ (fun _ _ => rfl)
  ext i
  simp only [Finset.mem_filter, Finset.mem_Icc]
  omega

lemma a382597_F_val_odd (n i : ℕ) (hi : i % 2 = 1) : a382597_F n i = ((n : ℤ) - 1) * i + 1 := by
  simp [a382597_F, hi]

lemma a382597_F_val_even (n i : ℕ) (hi : i % 2 = 0) : a382597_F n i = ((n : ℤ) + 1) * i - n := by
  simp [a382597_F, hi]

/-- For odd `n` every antidiagonal entry is odd. -/
lemma a382597_F_not_two_dvd (n i : ℕ) (hn : n % 2 = 1) : ¬ (2 : ℤ) ∣ a382597_F n i := by
  obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m + 1 := ⟨n / 2, by omega⟩
  unfold a382597_F
  split_ifs with hi
  · obtain ⟨k, rfl⟩ : ∃ k, i = 2 * k + 1 := ⟨i / 2, by omega⟩
    have e : (((2 * m + 1 : ℕ) : ℤ) - 1) * ((2 * k + 1 : ℕ) : ℤ) + 1
        = 2 * ((m : ℤ) * (2 * k + 1)) + 1 := by
      push_cast
      ring
    rw [e]
    generalize (m : ℤ) * (2 * k + 1) = X
    omega
  · obtain ⟨k, rfl⟩ : ∃ k, i = 2 * k := ⟨i / 2, by omega⟩
    have e : (((2 * m + 1 : ℕ) : ℤ) + 1) * ((2 * k : ℕ) : ℤ) - ((2 * m + 1 : ℕ) : ℤ)
        = 2 * (2 * ((m : ℤ) + 1) * k - m - 1) + 1 := by
      push_cast
      ring
    rw [e]
    generalize 2 * ((m : ℤ) + 1) * k = X
    omega

lemma a382597_part_two (n : ℕ) : (10 : ℤ) ∣ antiProd n ↔ (n % 2 = 0 ∧ n ≠ 0 ∧ n ≠ 2 ∧ n ≠ 6) := by
  have h2 : Prime (2 : ℤ) := Int.prime_two
  have ten : ∀ x : ℤ, (10 : ℤ) ∣ x ↔ (2 : ℤ) ∣ x ∧ (5 : ℤ) ∣ x := fun x => by omega
  constructor
  · intro h
    have hpar : n % 2 = 0 := by
      by_contra hn
      have h2d : (2 : ℤ) ∣ antiProd n := ((ten _).1 h).1
      rw [a382597_antiProd_eq, h2.dvd_finsetProd_iff] at h2d
      obtain ⟨i, -, hi⟩ := h2d
      exact a382597_F_not_two_dvd n i (by omega) hi
    refine ⟨hpar, ?_, ?_, ?_⟩
    · rintro rfl
      have e : antiProd 0 = 1 := by decide
      rw [e] at h
      omega
    · rintro rfl
      have e : antiProd 2 = 8 := by decide
      rw [e] at h
      omega
    · rintro rfl
      have e : antiProd 6 = 15814656 := by decide
      rw [e] at h
      omega
  · rintro ⟨hpar, h0, h2', h6⟩
    rw [ten, a382597_antiProd_eq]
    have hn1 : 1 ≤ n := by omega
    have mem : ∀ i, 1 ≤ i → i ≤ n → i ∈ Finset.Icc 1 n :=
      fun i a b => Finset.mem_Icc.2 ⟨a, b⟩
    refine ⟨dvd_trans ?_ (Finset.dvd_prod_of_mem (a382597_F n) (mem 1 le_rfl hn1)), ?_⟩
    · rw [a382597_F_val_odd n 1 (by norm_num)]
      push_cast
      omega
    · have hcase : n % 10 = 0 ∨ n % 10 = 2 ∨ n % 10 = 4 ∨ n % 10 = 6 ∨ n % 10 = 8 := by
        omega
      rcases hcase with h | h | h | h | h
      · refine dvd_trans ?_ (Finset.dvd_prod_of_mem (a382597_F n) (mem 1 le_rfl hn1))
        rw [a382597_F_val_odd n 1 (by norm_num)]
        push_cast
        omega
      · refine dvd_trans ?_ (Finset.dvd_prod_of_mem (a382597_F n) (mem 4 (by norm_num) (by omega)))
        rw [a382597_F_val_even n 4 (by norm_num)]
        push_cast
        omega
      · refine dvd_trans ?_ (Finset.dvd_prod_of_mem (a382597_F n) (mem 3 (by norm_num) (by omega)))
        rw [a382597_F_val_odd n 3 (by norm_num)]
        push_cast
        omega
      · refine dvd_trans ?_ (Finset.dvd_prod_of_mem (a382597_F n) (mem 8 (by norm_num) (by omega)))
        rw [a382597_F_val_even n 8 (by norm_num)]
        push_cast
        omega
      · refine dvd_trans ?_ (Finset.dvd_prod_of_mem (a382597_F n) (mem 7 (by norm_num) (by omega)))
        rw [a382597_F_val_odd n 7 (by norm_num)]
        push_cast
        omega


theorem wishpool_solution : wishpool_target_prop := ⟨a382597_part_one, a382597_part_two⟩
