import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic

/-!
# OEIS A206989: n×3 0..1 arrays avoiding 0 0 0 horizontally and 1 1 1 vertically

Part 1: the count satisfies a transfer recursion on the first two rows.
-/

namespace A206989

abbrev R := Fin 3 → Bool

/-- A row avoids `0 0 0` horizontally (for width 3 there is a single window). -/
def rowOK (r : R) : Prop := ¬ (r 0 = false ∧ r 1 = false ∧ r 2 = false)

/-- Three consecutive rows avoid `1 1 1` vertically in every column. -/
def colOK (r s t : R) : Prop := ∀ j, ¬ (r j = true ∧ s j = true ∧ t j = true)

instance : DecidablePred rowOK := fun r => by unfold rowOK; infer_instance
instance (r s t : R) : Decidable (colOK r s t) := by unfold colOK; infer_instance

/-- An `n × 3` 0..1 array avoiding `0 0 0` horizontally and `1 1 1` vertically. -/
def Good (n : ℕ) (A : Fin n → R) : Prop :=
  (∀ i, rowOK (A i)) ∧
    ∀ i : Fin n, ∀ h : i.val + 2 < n, colOK (A i) (A ⟨i.val + 1, by omega⟩) (A ⟨i.val + 2, h⟩)

instance (n : ℕ) (A : Fin n → R) : Decidable (Good n A) := by unfold Good; infer_instance

/-- The OEIS quantity: `a n` = number of good `n × 3` arrays. -/
def a (n : ℕ) : ℕ := Fintype.card {A : Fin n → R // Good n A}

lemma cons_mk {m : ℕ} (x : R) (B : Fin m → R) (k : ℕ) (h : k + 1 < m + 1) :
    (Fin.cons x B : Fin (m + 1) → R) ⟨k + 1, h⟩ = B ⟨k, by omega⟩ := rfl

lemma good_cons (n : ℕ) (x : R) (B : Fin (n + 2) → R) :
    Good (n + 3) (Fin.cons x B) ↔ rowOK x ∧ colOK x (B 0) (B 1) ∧ Good (n + 2) B := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨by simpa using h1 0, ?_, ?_, ?_⟩
    · have := h2 0 (by simp)
      simpa [cons_mk] using this
    · intro i; simpa using h1 i.succ
    · intro i hi
      have := h2 i.succ (by simp; omega)
      simpa [Fin.val_succ, cons_mk] using this
  · rintro ⟨hx, hc, hB1, hB2⟩
    refine ⟨?_, ?_⟩
    · intro i
      refine Fin.cases ?_ ?_ i
      · simpa using hx
      · intro j; simpa using hB1 j
    · intro i hi
      rcases i with ⟨_ | i, hi'⟩
      · simpa [cons_mk] using hc
      · have hi2 : i + 1 + 2 < n + 3 := hi
        have := hB2 ⟨i, by omega⟩ (by simp; omega)
        simpa [cons_mk] using this

/-- Number of good arrays of height `n + 2` whose first two rows are `x` and `y`. -/
def G (n : ℕ) (x y : R) : ℕ :=
  ∑ B : Fin (n + 2) → R, if Good (n + 2) B ∧ B 0 = x ∧ B 1 = y then 1 else 0

lemma G_succ_aux (n : ℕ) (x y : R) :
    G (n + 1) x y = ∑ B : Fin (n + 2) → R,
      if rowOK x ∧ colOK x y (B 1) ∧ Good (n + 2) B ∧ B 0 = y then 1 else 0 := by
  have h1 : G (n + 1) x y = ∑ p : R × (Fin (n + 2) → R),
      if Good (n + 3) (Fin.cons p.1 p.2) ∧ p.1 = x ∧ p.2 0 = y then 1 else 0 := by
    unfold G
    refine Fintype.sum_equiv (Fin.consEquiv (fun _ => R)).symm _ _ (fun A => ?_)
    rw [show (Fin.consEquiv (fun _ : Fin (n + 3) => R)).symm A = (A 0, Fin.tail A) from rfl]
    simp only [Fin.cons_self_tail]
    rfl
  rw [h1, Fintype.sum_prod_type, Finset.sum_eq_single x (fun b _ hb => by simp [hb]) (by simp)]
  refine Finset.sum_congr rfl (fun B _ => ?_)
  simp only [good_cons, true_and]
  congr 1
  apply propext
  constructor
  · rintro ⟨⟨hx, hc, hg⟩, hy⟩; subst hy; exact ⟨hx, hc, hg, rfl⟩
  · rintro ⟨hx, hc, hg, hy⟩; subst hy; exact ⟨⟨hx, hc, hg⟩, rfl⟩

lemma G_succ (n : ℕ) (x y : R) :
    G (n + 1) x y = ∑ z, if rowOK x ∧ colOK x y z then G n y z else 0 := by
  rw [G_succ_aux]
  unfold G
  have h : ∀ z, (if rowOK x ∧ colOK x y z then
      ∑ B : Fin (n + 2) → R, (if Good (n + 2) B ∧ B 0 = y ∧ B 1 = z then 1 else 0) else 0) =
      ∑ B : Fin (n + 2) → R,
        (if (rowOK x ∧ colOK x y z) ∧ (Good (n + 2) B ∧ B 0 = y ∧ B 1 = z) then 1 else 0) := by
    intro z
    by_cases hc : rowOK x ∧ colOK x y z
    · simp only [hc, true_and, ite_true]
    · simp only [hc, false_and, ite_false, Finset.sum_const_zero]
  rw [Finset.sum_congr rfl (fun z _ => h z), Finset.sum_comm]
  refine Finset.sum_congr rfl (fun B _ => ?_)
  rw [Finset.sum_eq_single (B 1)]
  · congr 1
    apply propext
    constructor
    · rintro ⟨hx, hc, hg, hy⟩; exact ⟨⟨hx, hc⟩, hg, hy, rfl⟩
    · rintro ⟨⟨hx, hc⟩, hg, hy, -⟩; exact ⟨hx, hc, hg, hy⟩
  · intro z _ hz
    rw [ite_cond_eq_false _ _ (eq_false ?_)]
    rintro ⟨-, -, -, h1⟩
    exact hz h1.symm
  · simp

/-! Part 2: the transfer vector and a finite certificate. -/

/-- One transfer step on functions of the first two rows. -/
def T (f : R → R → ℤ) : R → R → ℤ := fun x y => ∑ z, if rowOK x ∧ colOK x y z then f y z else 0

/-- `W n x y` is the transfer vector; it equals `G n x y` (see `G_eq_W`). -/
def W : ℕ → R → R → ℤ
  | 0 => fun x y => if rowOK x ∧ rowOK y then 1 else 0
  | n + 1 => T (W n)

def enc (r : R) : ℕ := (r 0).toNat + 2 * (r 1).toNat + 4 * (r 2).toNat

def tbl0 : R → R → ℤ := fun x y => ([0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1] : List ℤ).getD (enc x * 8 + enc y) 0
def tbl1 : R → R → ℤ := fun x y => ([0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 7, 3, 7, 3, 7, 3, 0, 7, 3, 3, 7, 7, 3, 3, 0, 3, 3, 1, 7, 3, 3, 1, 0, 7, 7, 7, 3, 3, 3, 3, 0, 3, 7, 3, 3, 1, 3, 1, 0, 7, 3, 3, 3, 3, 1, 1, 0, 3, 3, 1, 3, 1, 1, 0] : List ℤ).getD (enc x * 8 + enc y) 0
def tbl2 : R → R → ℤ := fun x y => ([0, 0, 0, 0, 0, 0, 0, 0, 0, 21, 33, 13, 33, 13, 21, 7, 0, 33, 21, 13, 33, 21, 13, 7, 0, 21, 21, 7, 33, 13, 13, 3, 0, 33, 33, 21, 21, 13, 13, 7, 0, 21, 33, 13, 21, 7, 13, 3, 0, 33, 21, 13, 21, 13, 7, 3, 0, 21, 21, 7, 21, 7, 7, 0] : List ℤ).getD (enc x * 8 + enc y) 0
def tbl3 : R → R → ℤ := fun x y => ([0, 0, 0, 0, 0, 0, 0, 0, 0, 87, 141, 67, 141, 67, 111, 49, 0, 141, 87, 67, 141, 111, 67, 49, 0, 87, 87, 33, 141, 67, 67, 21, 0, 141, 141, 111, 87, 67, 67, 49, 0, 87, 141, 67, 87, 33, 67, 21, 0, 141, 87, 67, 87, 67, 33, 21, 0, 87, 87, 33, 87, 33, 33, 0] : List ℤ).getD (enc x * 8 + enc y) 0
def tbl4 : R → R → ℤ := fun x y => ([0, 0, 0, 0, 0, 0, 0, 0, 0, 393, 663, 295, 663, 295, 503, 207, 0, 663, 393, 295, 663, 503, 295, 207, 0, 393, 393, 141, 663, 295, 295, 87, 0, 663, 663, 503, 393, 295, 295, 207, 0, 393, 663, 295, 393, 141, 295, 87, 0, 663, 393, 295, 393, 295, 141, 87, 0, 393, 393, 141, 393, 141, 141, 0] : List ℤ).getD (enc x * 8 + enc y) 0
def tbl5 : R → R → ℤ := fun x y => ([0, 0, 0, 0, 0, 0, 0, 0, 0, 1829, 3019, 1351, 3019, 1351, 2267, 927, 0, 3019, 1829, 1351, 3019, 2267, 1351, 927, 0, 1829, 1829, 663, 3019, 1351, 1351, 393, 0, 3019, 3019, 2267, 1829, 1351, 1351, 927, 0, 1829, 3019, 1351, 1829, 663, 1351, 393, 0, 3019, 1829, 1351, 1829, 1351, 663, 393, 0, 1829, 1829, 663, 1829, 663, 663, 0] : List ℤ).getD (enc x * 8 + enc y) 0
def tbl6 : R → R → ℤ := fun x y => ([0, 0, 0, 0, 0, 0, 0, 0, 0, 8305, 13763, 6199, 13763, 6199, 10435, 4321, 0, 13763, 8305, 6199, 13763, 10435, 6199, 4321, 0, 8305, 8305, 3019, 13763, 6199, 6199, 1829, 0, 13763, 13763, 10435, 8305, 6199, 6199, 4321, 0, 8305, 13763, 6199, 8305, 3019, 6199, 1829, 0, 13763, 8305, 6199, 8305, 6199, 3019, 1829, 0, 8305, 8305, 3019, 8305, 3019, 3019, 0] : List ℤ).getD (enc x * 8 + enc y) 0
def tbl7 : R → R → ℤ := fun x y => ([0, 0, 0, 0, 0, 0, 0, 0, 0, 37961, 62985, 28267, 62985, 28267, 47619, 19629, 0, 62985, 37961, 28267, 62985, 47619, 28267, 19629, 0, 37961, 37961, 13763, 62985, 28267, 28267, 8305, 0, 62985, 62985, 47619, 37961, 28267, 28267, 19629, 0, 37961, 62985, 28267, 37961, 13763, 28267, 8305, 0, 62985, 37961, 28267, 37961, 28267, 13763, 8305, 0, 37961, 37961, 13763, 37961, 13763, 13763, 0] : List ℤ).getD (enc x * 8 + enc y) 0
def tbl8 : R → R → ℤ := fun x y => ([0, 0, 0, 0, 0, 0, 0, 0, 0, 173589, 287713, 129213, 287713, 129213, 217509, 89685, 0, 287713, 173589, 129213, 287713, 217509, 129213, 89685, 0, 173589, 173589, 62985, 287713, 129213, 129213, 37961, 0, 287713, 287713, 217509, 173589, 129213, 129213, 89685, 0, 173589, 287713, 129213, 173589, 62985, 129213, 37961, 0, 287713, 173589, 129213, 173589, 129213, 62985, 37961, 0, 173589, 173589, 62985, 173589, 62985, 62985, 0] : List ℤ).getD (enc x * 8 + enc y) 0

theorem W0 : W 0 = tbl0 := by
  funext x y; revert x y; decide

theorem W1 : W 1 = tbl1 := by
  funext x y; show T (W 0) x y = _; rw [W0]; revert x y; decide

theorem W2 : W 2 = tbl2 := by
  funext x y; show T (W 1) x y = _; rw [W1]; revert x y; decide

theorem W3 : W 3 = tbl3 := by
  funext x y; show T (W 2) x y = _; rw [W2]; revert x y; decide

theorem W4 : W 4 = tbl4 := by
  funext x y; show T (W 3) x y = _; rw [W3]; revert x y; decide

theorem W5 : W 5 = tbl5 := by
  funext x y; show T (W 4) x y = _; rw [W4]; revert x y; decide

theorem W6 : W 6 = tbl6 := by
  funext x y; show T (W 5) x y = _; rw [W5]; revert x y; decide

theorem W7 : W 7 = tbl7 := by
  funext x y; show T (W 6) x y = _; rw [W6]; revert x y; decide

theorem W8 : W 8 = tbl8 := by
  funext x y; show T (W 7) x y = _; rw [W7]; revert x y; decide

/-- Coefficients of the certificate: `∑ i, d i * W (j + 1 + i)` vanishes. -/
def d : Fin 8 → ℤ := ![-1, 3, -1, 5, -11, -5, -3, 1]

def E (j : ℕ) : R → R → ℤ := fun x y => ∑ i : Fin 8, d i * W (j + 1 + i) x y

theorem E_zero : E 0 = 0 := by
  funext x y
  simp only [E, Fin.sum_univ_eight, d, Matrix.cons_val, zero_add]
  rw [show (0 : Fin 8).val = 0 from rfl]
  simp only [Fin.val_one, Fin.val_two]
  norm_num [W1, W2, W3, W4, W5, W6, W7, W8]
  revert x y; decide

theorem E_succ (j : ℕ) : E (j + 1) = T (E j) := by
  funext x y
  simp only [E, T]
  rw [show (fun i : Fin 8 => d i * W (j + 1 + 1 + i) x y) =
      fun i : Fin 8 => d i * ∑ z, if rowOK x ∧ colOK x y z then W (j + 1 + i) y z else 0 by
    funext i; congr 1; rw [show j + 1 + 1 + (i : ℕ) = (j + 1 + i) + 1 by omega]; rfl]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun z _ => ?_)
  split_ifs <;> simp

theorem E_eq_zero (j : ℕ) : E j = 0 := by
  induction j with
  | zero => exact E_zero
  | succ j ih => rw [E_succ, ih]; funext x y; simp [T]

/-! Part 3: linking the count to the transfer vector, and the main theorem. -/

lemma G_zero (x y : R) : G 0 x y = if rowOK x ∧ rowOK y then 1 else 0 := by
  unfold G
  rw [Finset.sum_eq_single ![x, y]]
  · congr 1
    apply propext
    constructor
    · rintro ⟨⟨h1, -⟩, -, -⟩; exact ⟨by simpa using h1 0, by simpa using h1 1⟩
    · rintro ⟨hx, hy⟩
      refine ⟨⟨?_, fun i h => absurd h (by omega)⟩, by simp, by simp⟩
      intro i; fin_cases i <;> simpa
  · intro B _ hB
    rw [ite_cond_eq_false _ _ (eq_false ?_)]
    rintro ⟨-, h0, h1⟩
    apply hB
    funext i; fin_cases i <;> simp [h0, h1]
  · simp

lemma G_eq_W (n : ℕ) (x y : R) : (G n x y : ℤ) = W n x y := by
  induction n generalizing x y with
  | zero => rw [G_zero]; simp only [W]; split_ifs <;> simp
  | succ n ih =>
    rw [G_succ]
    simp only [W, T, Nat.cast_sum, Nat.cast_ite, Nat.cast_zero, ih]

lemma a_eq (n : ℕ) : a (n + 2) = ∑ x, ∑ y, G n x y := by
  unfold a G
  rw [Fintype.card_subtype, Finset.card_filter]
  rw [Finset.sum_congr rfl (fun x _ => Finset.sum_comm), Finset.sum_comm]
  refine Finset.sum_congr rfl (fun B _ => ?_)
  rw [Finset.sum_eq_single (B 0) (fun b _ hb => Finset.sum_eq_zero (fun c _ => by
      rw [ite_cond_eq_false _ _ (eq_false ?_)]; rintro ⟨-, h, -⟩; exact hb h.symm)) (by simp)]
  rw [Finset.sum_eq_single (B 1) (fun c _ hc => by rw [ite_cond_eq_false _ _ (eq_false ?_)]; rintro ⟨-, -, h⟩; exact hc h.symm)
      (by simp)]
  simp

lemma sumW (m : ℕ) : ∑ x, ∑ y, W m x y = (a (m + 2) : ℤ) := by
  rw [a_eq]; push_cast; simp only [G_eq_W]

lemma sumE (j : ℕ) : ∑ x, ∑ y, E j x y = ∑ i : Fin 8, d i * (a (j + 1 + i + 2) : ℤ) := by
  simp only [E, ← sumW, Finset.mul_sum]
  rw [Finset.sum_congr rfl (fun x _ => Finset.sum_comm), Finset.sum_comm]

/-- **Hardin's empirical formula for OEIS A206989 holds.** For every `n ≥ 10`,
`a(n) = 3a(n-1) + 5a(n-2) + 11a(n-3) - 5a(n-4) + a(n-5) - 3a(n-6) + a(n-7)`. -/
theorem a206989_recurrence (n : ℕ) (hn : 10 ≤ n) :
    (a n : ℤ) = 3 * a (n - 1) + 5 * a (n - 2) + 11 * a (n - 3) - 5 * a (n - 4) + a (n - 5)
      - 3 * a (n - 6) + a (n - 7) := by
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 10 := ⟨n - 10, by omega⟩
  have h := sumE j
  rw [E_eq_zero] at h
  have v3 : ((3 : Fin 8) : ℕ) = 3 := rfl
  have v4 : ((4 : Fin 8) : ℕ) = 4 := rfl
  have v5 : ((5 : Fin 8) : ℕ) = 5 := rfl
  have v6 : ((6 : Fin 8) : ℕ) = 6 := rfl
  have v7 : ((7 : Fin 8) : ℕ) = 7 := rfl
  simp only [Pi.zero_apply, Finset.sum_const_zero, Fin.sum_univ_eight, d, Matrix.cons_val,
    Fin.val_zero, Fin.val_one, Fin.val_two, v3, v4, v5, v6, v7] at h
  rw [show j + 10 - 1 = j + 9 by omega, show j + 10 - 2 = j + 8 by omega,
    show j + 10 - 3 = j + 7 by omega, show j + 10 - 4 = j + 6 by omega,
    show j + 10 - 5 = j + 5 by omega, show j + 10 - 6 = j + 4 by omega,
    show j + 10 - 7 = j + 3 by omega]
  ring_nf at h ⊢
  linarith

/-- The recurrence does not hold at `n = 9`. -/
theorem a206989_fails_at_9 :
    (a 9 : ℤ) ≠ 3 * a 8 + 5 * a 7 + 11 * a 6 - 5 * a 5 + a 4 - 3 * a 3 + a 2 := by
  have h : ∀ m, (a (m + 2) : ℤ) = ∑ x, ∑ y, W m x y := fun m => (sumW m).symm
  rw [h 7, h 6, h 5, h 4, h 3, h 2, h 1, h 0, W7, W6, W5, W4, W3, W2, W1, W0]
  decide

/-- Sanity checks against the OEIS data: 49, 174, 840. -/
theorem a_two : a 2 = 49 := by
  have := sumW 0; rw [W0] at this; have h : ((a 2 : ℕ) : ℤ) = 49 := by rw [← this]; decide
  exact_mod_cast h

theorem a_three : a 3 = 174 := by
  have := sumW 1; rw [W1] at this; have h : ((a 3 : ℕ) : ℤ) = 174 := by rw [← this]; decide
  exact_mod_cast h

theorem a_four : a 4 = 840 := by
  have := sumW 2; rw [W2] at this; have h : ((a 4 : ℕ) : ℤ) = 840 := by rw [← this]; decide
  exact_mod_cast h

end A206989


#print axioms A206989.a206989_recurrence
#print axioms A206989.a206989_fails_at_9
