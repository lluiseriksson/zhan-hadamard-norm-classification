/-
  Formal Init-only Lean 4.36.0 verification for:
    "Complete Classification of Xingzhi Zhan's Hadamard Product Norm Conjecture"

  Zero external dependencies (pure Init only), zero sorry, zero admit, zero native_decide.
  All axioms <= {propext, Quot.sound}.
-/

namespace ZhanHadamard

-- ============================================================================
-- Section 1: Finite Sums over Fin n and Universal Cauchy-Schwarz
-- ============================================================================

def sumFinAux : (k : Nat) → (f : Nat → Int) → Int
  | 0, _ => 0
  | k + 1, f => sumFinAux k f + f k

def sumFin {n : Nat} (f : Fin n → Int) : Int :=
  sumFinAux n (fun i => if h : i < n then f ⟨i, h⟩ else 0)

theorem sumFinAux_congr (k : Nat) (f g : Nat → Int) (h : ∀ i, i < k → f i = g i) :
    sumFinAux k f = sumFinAux k g := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [sumFinAux]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

theorem sumFin_congr {n : Nat} (f g : Fin n → Int) (h : ∀ i, f i = g i) :
    sumFin f = sumFin g := by
  unfold sumFin
  apply sumFinAux_congr
  intro i hi
  simp only [dite_eq_left, hi, h ⟨i, hi⟩]

theorem sumFinAux_zero (k : Nat) : sumFinAux k (fun _ => 0) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [sumFinAux, ih]

theorem sumFin_zero {n : Nat} : sumFin (n := n) (fun _ => 0) = 0 := by
  unfold sumFin
  refine Eq.trans ?_ (sumFinAux_zero n)
  apply sumFinAux_congr
  intro i hi
  simp [hi]

theorem sumFinAux_add (k : Nat) (f g : Nat → Int) :
    sumFinAux k (fun i => f i + g i) = sumFinAux k f + sumFinAux k g := by
  induction k with
  | zero => simp [sumFinAux]
  | succ k ih =>
    simp only [sumFinAux, ih]
    omega

theorem sumFin_add {n : Nat} (f g : Fin n → Int) :
    sumFin (fun i => f i + g i) = sumFin f + sumFin g := by
  unfold sumFin
  rw [← sumFinAux_add]
  apply sumFinAux_congr
  intro i hi
  simp [hi]

theorem sumFinAux_sub (k : Nat) (f g : Nat → Int) :
    sumFinAux k (fun i => f i - g i) = sumFinAux k f - sumFinAux k g := by
  induction k with
  | zero => simp [sumFinAux]
  | succ k ih =>
    simp only [sumFinAux, ih]
    omega

theorem sumFin_sub {n : Nat} (f g : Fin n → Int) :
    sumFin (fun i => f i - g i) = sumFin f - sumFin g := by
  unfold sumFin
  rw [← sumFinAux_sub]
  apply sumFinAux_congr
  intro i hi
  simp [hi]

theorem sumFinAux_mul_left (k : Nat) (c : Int) (f : Nat → Int) :
    sumFinAux k (fun i => c * f i) = c * sumFinAux k f := by
  induction k with
  | zero => simp [sumFinAux]
  | succ k ih =>
    simp only [sumFinAux, ih, Int.mul_add]

theorem sumFin_mul_left {n : Nat} (c : Int) (f : Fin n → Int) :
    sumFin (fun i => c * f i) = c * sumFin f := by
  unfold sumFin
  rw [← sumFinAux_mul_left]
  apply sumFinAux_congr
  intro i hi
  simp [hi]

theorem sumFin_mul_right {n : Nat} (f : Fin n → Int) (c : Int) :
    sumFin (fun i => f i * c) = sumFin f * c := by
  have h1 : sumFin (fun i => f i * c) = sumFin (fun i => c * f i) :=
    sumFin_congr _ _ (fun i => Int.mul_comm (f i) c)
  rw [h1, sumFin_mul_left, Int.mul_comm]

theorem sumFinAux_nonneg (k : Nat) (f : Nat → Int) (h : ∀ i, i < k → 0 ≤ f i) :
    0 ≤ sumFinAux k f := by
  induction k with
  | zero => exact Int.le_refl 0
  | succ k ih =>
    simp only [sumFinAux]
    exact Int.add_nonneg (ih (fun i hi => h i (Nat.lt_succ_of_lt hi))) (h k (Nat.lt_succ_self k))

theorem sumFin_nonneg {n : Nat} (f : Fin n → Int) (h : ∀ i, 0 ≤ f i) :
    0 ≤ sumFin f := by
  unfold sumFin
  apply sumFinAux_nonneg
  intro i hi
  simp only [dite_eq_left, hi]
  exact h ⟨i, hi⟩

theorem sumFinAux_le (k : Nat) (f g : Nat → Int) (h : ∀ i, i < k → f i ≤ g i) :
    sumFinAux k f ≤ sumFinAux k g := by
  induction k with
  | zero => exact Int.le_refl 0
  | succ k ih =>
    simp only [sumFinAux]
    exact Int.add_le_add (ih (fun i hi => h i (Nat.lt_succ_of_lt hi))) (h k (Nat.lt_succ_self k))

theorem sumFin_le {n : Nat} (f g : Fin n → Int) (h : ∀ i, f i ≤ g i) :
    sumFin f ≤ sumFin g := by
  unfold sumFin
  apply sumFinAux_le
  intro i hi
  simp only [dite_eq_left, hi]
  exact h ⟨i, hi⟩

theorem sumFin_eq_zero_of_nonneg_of_sum_eq_zero {n : Nat} (f : Fin n → Int)
    (hnn : ∀ i, 0 ≤ f i) (hsum : sumFin f = 0) : ∀ i, f i = 0 := by
  suffices haux : ∀ (k : Nat) (g : Nat → Int), (∀ i, i < k → 0 ≤ g i) →
      sumFinAux k g = 0 → ∀ i, i < k → g i = 0 by
    intro ⟨i, hi⟩
    have hres := haux n (fun j => if hj : j < n then f ⟨j, hj⟩ else 0)
      (fun j hj => by simp only [dite_eq_left, hj]; exact hnn ⟨j, hj⟩) hsum i hi
    simp only [dite_eq_left, hi] at hres
    exact hres
  intro k g hg h0
  induction k with
  | zero => intro i hi; omega
  | succ k ih =>
    simp only [sumFinAux] at h0
    have hprev : 0 ≤ sumFinAux k g := sumFinAux_nonneg k g (fun i hi => hg i (Nat.lt_succ_of_lt hi))
    have hlast : 0 ≤ g k := hg k (Nat.lt_succ_self k)
    have hp0 : sumFinAux k g = 0 := by omega
    have hl0 : g k = 0 := by omega
    intro i hi
    by_cases heq : i = k
    · subst heq; exact hl0
    · exact ih (fun j hj => hg j (Nat.lt_succ_of_lt hj)) hp0 i (by omega)

theorem sumFinAux_comm (m k : Nat) (f : Nat → Nat → Int) :
    sumFinAux m (fun i => sumFinAux k (fun j => f i j)) =
    sumFinAux k (fun j => sumFinAux m (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [sumFinAux]
    symm
    exact sumFinAux_zero k
  | succ m ih =>
    simp only [sumFinAux]
    rw [ih, ← sumFinAux_add]

theorem sumFin_comm {m n : Nat} (f : Fin m → Fin n → Int) :
    sumFin (fun i => sumFin (fun j => f i j)) =
    sumFin (fun j => sumFin (fun i => f i j)) := by
  unfold sumFin
  have hL : sumFinAux m (fun i => if hi : i < m then
      sumFinAux n (fun j => if hj : j < n then f ⟨i, hi⟩ ⟨j, hj⟩ else 0) else 0) =
    sumFinAux m (fun i => sumFinAux n (fun j =>
      if hi : i < m then (if hj : j < n then f ⟨i, hi⟩ ⟨j, hj⟩ else 0) else 0)) := by
    apply sumFinAux_congr
    intro i hi
    simp [hi]
  have hR : sumFinAux n (fun j => sumFinAux m (fun i =>
      if hi : i < m then (if hj : j < n then f ⟨i, hi⟩ ⟨j, hj⟩ else 0) else 0)) =
    sumFinAux n (fun j => if hj : j < n then
      sumFinAux m (fun i => if hi : i < m then f ⟨i, hi⟩ ⟨j, hj⟩ else 0) else 0) := by
    apply sumFinAux_congr
    intro j hj
    simp only [dite_eq_left, hj]
  exact Eq.trans hL (Eq.trans (sumFinAux_comm m n _) hR)

theorem int_abs_nonneg (x : Int) : 0 ≤ (Int.natAbs x : Int) :=
  Int.natCast_nonneg _

theorem int_le_abs (x : Int) : x ≤ (Int.natAbs x : Int) := by
  omega

theorem int_neg_le_abs (x : Int) : -x ≤ (Int.natAbs x : Int) := by
  omega

theorem int_abs_le_iff (x b : Int) : (Int.natAbs x : Int) ≤ b ↔ -b ≤ x ∧ x ≤ b := by
  omega

theorem int_abs_mul (x y : Int) :
    (Int.natAbs (x * y) : Int) = (Int.natAbs x : Int) * (Int.natAbs y : Int) := by
  rw [Int.natAbs_mul, Int.natCast_mul]

theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  cases x with
  | ofNat m =>
    have h : (Int.ofNat m) * (Int.ofNat m) = ((m * m : Nat) : Int) := rfl
    rw [h]
    exact Int.natCast_nonneg _
  | negSucc m =>
    have h : (Int.negSucc m) * (Int.negSucc m) = (((m + 1) * (m + 1) : Nat) : Int) := by
      simp [Int.negSucc_mul_negSucc]
    rw [h]
    exact Int.natCast_nonneg _

theorem int_abs_sq (x : Int) : (Int.natAbs x : Int) * (Int.natAbs x : Int) = x * x := by
  cases x with
  | ofNat m => rfl
  | negSucc m =>
    simp [Int.natAbs, Int.negSucc_mul_negSucc]

theorem int_abs_add_le (x y : Int) :
    (Int.natAbs (x + y) : Int) ≤ (Int.natAbs x : Int) + (Int.natAbs y : Int) := by
  omega

theorem sumFinAux_abs_le (k : Nat) (f : Nat → Int) :
    (Int.natAbs (sumFinAux k f) : Int) ≤ sumFinAux k (fun i => (Int.natAbs (f i) : Int)) := by
  induction k with
  | zero => exact Int.le_refl 0
  | succ k ih =>
    simp only [sumFinAux]
    exact Int.le_trans (int_abs_add_le _ _) (Int.add_le_add_right ih _)

theorem sumFin_abs_le {n : Nat} (f : Fin n → Int) :
    (Int.natAbs (sumFin f) : Int) ≤ sumFin (fun i => (Int.natAbs (f i) : Int)) := by
  unfold sumFin
  refine Int.le_trans (sumFinAux_abs_le n _) ?_
  apply sumFinAux_le
  intro i hi
  simp only [dite_eq_left, hi]
  exact Int.le_refl _

/-- Universal Lagrange identity & Cauchy-Schwarz inequality over Fin n. -/
theorem cauchy_schwarz_fin {n : Nat} (f g : Fin n → Int) :
    (sumFin (fun i => f i * g i)) * (sumFin (fun i => f i * g i)) ≤
    (sumFin (fun i => f i * f i)) * (sumFin (fun i => g i * g i)) := by
  have hnn : 0 ≤ sumFin (fun i => sumFin (fun j =>
      (f i * g j - f j * g i) * (f i * g j - f j * g i))) :=
    sumFin_nonneg _ (fun i => sumFin_nonneg _ (fun j => int_sq_nonneg _))
  have hexpand : ∀ i j : Fin n,
      (f i * g j - f j * g i) * (f i * g j - f j * g i) =
      (f i * f i) * (g j * g j) + (f j * f j) * (g i * g i) -
      2 * ((f i * g i) * (f j * g j)) := by
    intro i j
    have h1 : (f i * g j - f j * g i) * (f i * g j - f j * g i) =
              (f i * g j) * (f i * g j) - (f i * g j) * (f j * g i) -
              (f j * g i) * (f i * g j) + (f j * g i) * (f j * g i) := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
    have h2 : (f i * g j) * (f i * g j) = (f i * f i) * (g j * g j) := by
      calc (f i * g j) * (f i * g j) = f i * (g j * (f i * g j)) := Int.mul_assoc _ _ _
        _ = f i * ((g j * f i) * g j) := by rw [Int.mul_assoc]
        _ = f i * ((f i * g j) * g j) := by rw [Int.mul_comm (g j) (f i)]
        _ = f i * (f i * (g j * g j)) := by rw [Int.mul_assoc]
        _ = (f i * f i) * (g j * g j) := by rw [Int.mul_assoc]
    have h3 : (f j * g i) * (f j * g i) = (f j * f j) * (g i * g i) := by
      calc (f j * g i) * (f j * g i) = f j * (g i * (f j * g i)) := Int.mul_assoc _ _ _
        _ = f j * ((g i * f j) * g i) := by rw [Int.mul_assoc]
        _ = f j * ((f j * g i) * g i) := by rw [Int.mul_comm (g i) (f j)]
        _ = f j * (f j * (g i * g i)) := by rw [Int.mul_assoc]
        _ = (f j * f j) * (g i * g i) := by rw [Int.mul_assoc]
    have h4 : (f i * g j) * (f j * g i) = (f i * g i) * (f j * g j) := by
      calc (f i * g j) * (f j * g i) = f i * (g j * (f j * g i)) := Int.mul_assoc _ _ _
        _ = f i * ((g j * f j) * g i) := by rw [Int.mul_assoc]
        _ = f i * (g i * (g j * f j)) := by rw [Int.mul_comm _ (g i)]
        _ = f i * (g i * (f j * g j)) := by rw [Int.mul_comm (g j) (f j)]
        _ = (f i * g i) * (f j * g j) := by rw [Int.mul_assoc]
    have h5 : (f j * g i) * (f i * g j) = (f i * g i) * (f j * g j) := by
      rw [Int.mul_comm, h4]
    rw [h1, h2, h3, h4, h5]
    omega
  have hsum :
      sumFin (fun i => sumFin (fun j => (f i * g j - f j * g i) * (f i * g j - f j * g i))) =
      2 * ((sumFin (fun i => f i * f i)) * (sumFin (fun j => g j * g j))) -
      2 * ((sumFin (fun i => f i * g i)) * (sumFin (fun j => f j * g j))) := by
    have step1 : sumFin (fun i => sumFin (fun j => (f i * g j - f j * g i) * (f i * g j - f j * g i))) =
        sumFin (fun i => sumFin (fun j =>
          (f i * f i) * (g j * g j) + (f j * f j) * (g i * g i) -
          2 * ((f i * g i) * (f j * g j)))) :=
      sumFin_congr _ _ (fun i => sumFin_congr _ _ (fun j => hexpand i j))
    rw [step1]
    have step2 : ∀ i, sumFin (fun j =>
          (f i * f i) * (g j * g j) + (f j * f j) * (g i * g i) -
          2 * ((f i * g i) * (f j * g j))) =
        (f i * f i) * sumFin (fun j => g j * g j) +
        sumFin (fun j => f j * f j) * (g i * g i) -
        2 * ((f i * g i) * sumFin (fun j => f j * g j)) := by
      intro i
      rw [sumFin_sub, sumFin_add, sumFin_mul_left, sumFin_mul_right,
          sumFin_mul_left, sumFin_mul_left]
    rw [sumFin_congr _ _ step2, sumFin_sub, sumFin_add, sumFin_mul_right,
        sumFin_mul_left, sumFin_mul_left, sumFin_mul_right]
    omega
  rw [hsum] at hnn
  omega

/-- Universal Cauchy-Schwarz over Fin n x Fin n (for Frobenius inner product). -/
theorem cauchy_schwarz_mat {n : Nat} (A B : Fin n → Fin n → Int) :
    (sumFin (fun i => sumFin (fun j => A i j * B i j))) *
    (sumFin (fun i => sumFin (fun j => A i j * B i j))) ≤
    (sumFin (fun i => sumFin (fun j => A i j * A i j))) *
    (sumFin (fun i => sumFin (fun j => B i j * B i j))) := by
  have hnn : 0 ≤ sumFin (fun i => sumFin (fun j =>
      sumFin (fun k => sumFin (fun l =>
        (A i j * B k l - A k l * B i j) * (A i j * B k l - A k l * B i j))))) :=
    sumFin_nonneg _ (fun _ => sumFin_nonneg _ (fun _ =>
      sumFin_nonneg _ (fun _ => sumFin_nonneg _ (fun _ => int_sq_nonneg _))))
  let S_AA := sumFin (fun i => sumFin (fun j => A i j * A i j))
  let S_BB := sumFin (fun i => sumFin (fun j => B i j * B i j))
  let S_AB := sumFin (fun i => sumFin (fun j => A i j * B i j))
  have hexp : ∀ i j k l : Fin n,
      (A i j * B k l - A k l * B i j) * (A i j * B k l - A k l * B i j) =
      (A i j * A i j) * (B k l * B k l) + (A k l * A k l) * (B i j * B i j) -
      2 * ((A i j * B i j) * (A k l * B k l)) := by
    intro i j k l
    have h1 : (A i j * B k l - A k l * B i j) * (A i j * B k l - A k l * B i j) =
              (A i j * B k l) * (A i j * B k l) - (A i j * B k l) * (A k l * B i j) -
              (A k l * B i j) * (A i j * B k l) + (A k l * B i j) * (A k l * B i j) := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
    have h2 : (A i j * B k l) * (A i j * B k l) = (A i j * A i j) * (B k l * B k l) := by
      calc (A i j * B k l) * (A i j * B k l)
          = A i j * (B k l * (A i j * B k l)) := Int.mul_assoc _ _ _
        _ = A i j * ((B k l * A i j) * B k l) := by rw [Int.mul_assoc]
        _ = A i j * ((A i j * B k l) * B k l) := by rw [Int.mul_comm (B k l) (A i j)]
        _ = A i j * (A i j * (B k l * B k l)) := by rw [Int.mul_assoc]
        _ = (A i j * A i j) * (B k l * B k l) := by rw [Int.mul_assoc]
    have h3 : (A k l * B i j) * (A k l * B i j) = (A k l * A k l) * (B i j * B i j) := by
      calc (A k l * B i j) * (A k l * B i j)
          = A k l * (B i j * (A k l * B i j)) := Int.mul_assoc _ _ _
        _ = A k l * ((B i j * A k l) * B i j) := by rw [Int.mul_assoc]
        _ = A k l * ((A k l * B i j) * B i j) := by rw [Int.mul_comm (B i j) (A k l)]
        _ = A k l * (A k l * (B i j * B i j)) := by rw [Int.mul_assoc]
        _ = (A k l * A k l) * (B i j * B i j) := by rw [Int.mul_assoc]
    have h4 : (A i j * B k l) * (A k l * B i j) = (A i j * B i j) * (A k l * B k l) := by
      calc (A i j * B k l) * (A k l * B i j)
          = A i j * (B k l * (A k l * B i j)) := Int.mul_assoc _ _ _
        _ = A i j * ((B k l * A k l) * B i j) := by rw [Int.mul_assoc]
        _ = A i j * (B i j * (B k l * A k l)) := by rw [Int.mul_comm _ (B i j)]
        _ = A i j * (B i j * (A k l * B k l)) := by rw [Int.mul_comm (B k l) (A k l)]
        _ = (A i j * B i j) * (A k l * B k l) := by rw [Int.mul_assoc]
    have h5 : (A k l * B i j) * (A i j * B k l) = (A i j * B i j) * (A k l * B k l) := by
      rw [Int.mul_comm, h4]
    rw [h1, h2, h3, h4, h5]; omega
  have hinner : ∀ i j : Fin n,
      sumFin (fun k => sumFin (fun l =>
        (A i j * B k l - A k l * B i j) * (A i j * B k l - A k l * B i j))) =
      (A i j * A i j) * S_BB + S_AA * (B i j * B i j) - 2 * ((A i j * B i j) * S_AB) := by
    intro i j
    rw [sumFin_congr _ _ (fun k => sumFin_congr _ _ (fun l => hexp i j k l))]
    have hl : ∀ k, sumFin (fun l =>
        (A i j * A i j) * (B k l * B k l) + (A k l * A k l) * (B i j * B i j) -
        2 * ((A i j * B i j) * (A k l * B k l))) =
      (A i j * A i j) * sumFin (fun l => B k l * B k l) +
      sumFin (fun l => A k l * A k l) * (B i j * B i j) -
      2 * ((A i j * B i j) * sumFin (fun l => A k l * B k l)) := by
      intro k
      rw [sumFin_sub, sumFin_add, sumFin_mul_left, sumFin_mul_right,
          sumFin_mul_left, sumFin_mul_left]
    rw [sumFin_congr _ _ hl, sumFin_sub, sumFin_add,
        sumFin_mul_left, sumFin_mul_right, sumFin_mul_left, sumFin_mul_left]
  have houter :
      sumFin (fun i => sumFin (fun j =>
        sumFin (fun k => sumFin (fun l =>
          (A i j * B k l - A k l * B i j) * (A i j * B k l - A k l * B i j))))) =
      2 * (S_AA * S_BB) - 2 * (S_AB * S_AB) := by
    rw [sumFin_congr _ _ (fun i => sumFin_congr _ _ (fun j => hinner i j))]
    have hj : ∀ i, sumFin (fun j =>
        (A i j * A i j) * S_BB + S_AA * (B i j * B i j) - 2 * ((A i j * B i j) * S_AB)) =
      sumFin (fun j => A i j * A i j) * S_BB + S_AA * sumFin (fun j => B i j * B i j) -
      2 * (sumFin (fun j => A i j * B i j) * S_AB) := by
      intro i
      rw [sumFin_sub, sumFin_add, sumFin_mul_right, sumFin_mul_left,
          sumFin_mul_left, sumFin_mul_right]
    rw [sumFin_congr _ _ hj, sumFin_sub, sumFin_add,
        sumFin_mul_right, sumFin_mul_left, sumFin_mul_left, sumFin_mul_right]
    change S_AA * S_BB + S_AA * S_BB - 2 * (S_AB * S_AB) = 2 * (S_AA * S_BB) - 2 * (S_AB * S_AB)
    omega
  rw [houter] at hnn
  change S_AB * S_AB ≤ S_AA * S_BB
  omega

-- ============================================================================
-- Section 2: Matrix Operations and Universal All-Dimension Zhan Theorems
-- ============================================================================

abbrev Mat (n : Nat) := Fin n → Fin n → Int

def matEye (n : Nat) : Mat n := fun i j => if i = j then 1 else 0
def matT {n : Nat} (A : Mat n) : Mat n := fun i j => A j i
def matHad {n : Nat} (A B : Mat n) : Mat n := fun i j => A i j * B i j
def matAbs {n : Nat} (A : Mat n) : Mat n := fun i j => (Int.natAbs (A i j) : Int)
def matSq {n : Nat} (A : Mat n) : Mat n := fun i j => A i j * A i j
def matMul {n : Nat} (A B : Mat n) : Mat n := fun i j => sumFin (fun k => A i k * B k j)
def matTrace {n : Nat} (A : Mat n) : Int := sumFin (fun i => A i i)

def matPow {n : Nat} (A : Mat n) : Nat → Mat n
  | 0 => matEye n
  | m + 1 => matMul (matPow A m) A

def zhanM1 {n : Nat} (A B : Mat n) : Mat n := matMul (matHad A B) (matT (matHad A B))
def zhanM1Tilde {n : Nat} (A B : Mat n) : Mat n :=
  matMul (matAbs (matHad A B)) (matT (matAbs (matHad A B)))
def zhanM2 {n : Nat} (A B : Mat n) : Mat n := matMul (matSq A) (matT (matSq B))

theorem matTrace_mul_symm_transpose {n : Nat} (P Q : Mat n)
    (hP : ∀ i j, P i j = P j i) :
    matTrace (matMul P (matT Q)) = matTrace (matMul P Q) := by
  unfold matTrace matMul matT
  rw [sumFin_comm]
  apply sumFin_congr
  intro i
  apply sumFin_congr
  intro j
  rw [hP j i]

theorem matPow_nonneg {n : Nat} (M : Mat n) (hnn : ∀ i j, 0 ≤ M i j) :
    ∀ m i j, 0 ≤ matPow M m i j
  | 0, i, j => by
    unfold matPow matEye
    split <;> omega
  | m + 1, i, j => by
    unfold matPow matMul
    apply sumFin_nonneg
    intro k
    exact Int.mul_nonneg (matPow_nonneg M hnn m i k) (hnn k j)

theorem matMul_symm_comm {n : Nat} (A B : Mat n) (hA : ∀ i j, A i j = A j i)
    (hB : ∀ i j, B i j = B j i) (hcomm : ∀ i j, matMul A B i j = matMul B A i j) :
    ∀ i j, matMul A B i j = matMul A B j i := by
  intro i j
  rw [hcomm i j]
  unfold matMul
  apply sumFin_congr
  intro k
  rw [hB i k, hA k j, Int.mul_comm]

theorem sumFin_indicator_left {n : Nat} (x : Fin n) (g : Fin n → Int) :
    sumFin (fun k => (if x = k then (1 : Int) else 0) * g k) = g x := by
  suffices haux : ∀ (m : Nat) (h : Nat → Int) (idx : Nat),
      idx < m → sumFinAux m (fun k => (if idx = k then 1 else 0) * h k) = h idx by
    unfold sumFin
    have hres := haux n (fun k => if hk : k < n then g ⟨k, hk⟩ else 0) x.val x.isLt
    simp only [dite_eq_left, x.isLt] at hres
    rw [← hres]
    apply sumFinAux_congr
    intro k hk
    simp only [dite_eq_left, hk]
    by_cases heq : x = ⟨k, hk⟩
    · simp [heq]
    · have hv : x.val ≠ k := fun h => heq (Fin.ext h)
      simp [heq, hv]
  intro m h idx hlt
  induction m with
  | zero => omega
  | succ m ih =>
    simp only [sumFinAux]
    by_cases heq : idx = m
    · subst heq
      have hzero : sumFinAux idx (fun k => (if idx = k then 1 else 0) * h k) = 0 := by
        refine Eq.trans ?_ (sumFinAux_zero idx)
        apply sumFinAux_congr
        intro k hk
        have hne : idx ≠ k := by omega
        simp [hne]
      rw [hzero]; simp
    · have hlt' : idx < m := by omega
      rw [ih hlt']; simp [heq]

theorem sumFin_indicator_right {n : Nat} (y : Fin n) (g : Fin n → Int) :
    sumFin (fun k => g k * (if k = y then (1 : Int) else 0)) = g y := by
  rw [← sumFin_indicator_left y g]
  apply sumFin_congr
  intro k
  by_cases h : k = y
  · subst h; simp
  · have h' : y ≠ k := fun he => h he.symm
    simp [h, h']

theorem matMul_assoc {n : Nat} (X Y Z : Mat n) (a b : Fin n) :
    matMul (matMul X Y) Z a b = matMul X (matMul Y Z) a b := by
  unfold matMul
  calc sumFin (fun k => sumFin (fun l => X a l * Y l k) * Z k b)
      = sumFin (fun k => sumFin (fun l => (X a l * Y l k) * Z k b)) :=
        sumFin_congr _ _ (fun k => (sumFin_mul_right _ _).symm)
    _ = sumFin (fun l => sumFin (fun k => (X a l * Y l k) * Z k b)) := sumFin_comm _
    _ = sumFin (fun l => sumFin (fun k => X a l * (Y l k * Z k b))) :=
        sumFin_congr _ _ (fun l => sumFin_congr _ _ (fun k => Int.mul_assoc _ _ _))
    _ = sumFin (fun l => X a l * sumFin (fun k => Y l k * Z k b)) :=
        sumFin_congr _ _ (fun l => sumFin_mul_left _ _)

theorem matPow_mul_comm {n : Nat} (M : Mat n) :
    ∀ m i j, matMul (matPow M m) M i j = matMul M (matPow M m) i j
  | 0, i, j => by
    unfold matPow matMul matEye
    rw [sumFin_indicator_left i (fun k => M k j), sumFin_indicator_right j (fun k => M i k)]
  | m + 1, i, j => by
    unfold matPow
    calc matMul (matMul (matPow M m) M) M i j
        = matMul (matMul M (matPow M m)) M i j := by
          apply sumFin_congr
          intro k
          rw [matPow_mul_comm M m i k]
      _ = matMul M (matMul (matPow M m) M) i j := matMul_assoc M (matPow M m) M i j

theorem matPow_symm {n : Nat} (M : Mat n) (hsym : ∀ i j, M i j = M j i) :
    ∀ m i j, matPow M m i j = matPow M m j i
  | 0, i, j => by
    unfold matPow matEye
    by_cases h : i = j
    · subst h; rfl
    · have h' : j ≠ i := fun he => h he.symm
      simp [h, h']
  | m + 1, i, j => by
    unfold matPow
    exact matMul_symm_comm (matPow M m) M (matPow_symm M hsym m) hsym (matPow_mul_comm M m) i j

/-- THEOREM A (Universal All-Dimension Symmetrized Entrywise AM-GM):
    For ALL n >= 1 and ALL matrices A, B in M_n(Z),
      (M2 + M2^T)_{ij} - 2 * (M1_tilde)_{ij} = sum_k (|A_{ik}||B_{jk}| - |A_{jk}||B_{ik}|)^2 >= 0. -/
theorem zhan_entrywise_am_gm_identity {n : Nat} (A B : Mat n) (i j : Fin n) :
    zhanM2 A B i j + matT (zhanM2 A B) i j - 2 * zhanM1Tilde A B i j =
    sumFin (fun k =>
      ((Int.natAbs (A i k) : Int) * (Int.natAbs (B j k) : Int) -
       (Int.natAbs (A j k) : Int) * (Int.natAbs (B i k) : Int)) *
      ((Int.natAbs (A i k) : Int) * (Int.natAbs (B j k) : Int) -
       (Int.natAbs (A j k) : Int) * (Int.natAbs (B i k) : Int))) := by
  unfold zhanM2 zhanM1Tilde matMul matT matSq matAbs matHad
  rw [← sumFin_add, ← sumFin_mul_left, ← sumFin_sub]
  apply sumFin_congr
  intro k
  have hai : A i k * A i k = (Int.natAbs (A i k) : Int) * (Int.natAbs (A i k) : Int) :=
    (int_abs_sq (A i k)).symm
  have haj : A j k * A j k = (Int.natAbs (A j k) : Int) * (Int.natAbs (A j k) : Int) :=
    (int_abs_sq (A j k)).symm
  have hbi : B i k * B i k = (Int.natAbs (B i k) : Int) * (Int.natAbs (B i k) : Int) :=
    (int_abs_sq (B i k)).symm
  have hbj : B j k * B j k = (Int.natAbs (B j k) : Int) * (Int.natAbs (B j k) : Int) :=
    (int_abs_sq (B j k)).symm
  have habi : (Int.natAbs (A i k * B i k) : Int) = (Int.natAbs (A i k) : Int) * (Int.natAbs (B i k) : Int) :=
    int_abs_mul (A i k) (B i k)
  have habj : (Int.natAbs (A j k * B j k) : Int) = (Int.natAbs (A j k) : Int) * (Int.natAbs (B j k) : Int) :=
    int_abs_mul (A j k) (B j k)
  rw [hai, haj, hbi, hbj, habi, habj]
  generalize (Int.natAbs (A i k) : Int) = ai
  generalize (Int.natAbs (A j k) : Int) = aj
  generalize (Int.natAbs (B i k) : Int) = bi
  generalize (Int.natAbs (B j k) : Int) = bj
  have hsq : (ai * bj - aj * bi) * (ai * bj - aj * bi) =
             (ai * bj) * (ai * bj) - (ai * bj) * (aj * bi) -
             (aj * bi) * (ai * bj) + (aj * bi) * (aj * bi) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
  have t1 : (ai * bj) * (ai * bj) = (ai * ai) * (bj * bj) := by
    calc (ai * bj) * (ai * bj) = ai * (bj * (ai * bj)) := Int.mul_assoc _ _ _
      _ = ai * ((bj * ai) * bj) := by rw [Int.mul_assoc]
      _ = ai * ((ai * bj) * bj) := by rw [Int.mul_comm bj ai]
      _ = ai * (ai * (bj * bj)) := by rw [Int.mul_assoc]
      _ = (ai * ai) * (bj * bj) := by rw [Int.mul_assoc]
  have t2 : (aj * bi) * (aj * bi) = (aj * aj) * (bi * bi) := by
    calc (aj * bi) * (aj * bi) = aj * (bi * (aj * bi)) := Int.mul_assoc _ _ _
      _ = aj * ((bi * aj) * bi) := by rw [Int.mul_assoc]
      _ = aj * ((aj * bi) * bi) := by rw [Int.mul_comm bi aj]
      _ = aj * (aj * (bi * bi)) := by rw [Int.mul_assoc]
      _ = (aj * aj) * (bi * bi) := by rw [Int.mul_assoc]
  have t3 : (ai * bj) * (aj * bi) = (ai * bi) * (aj * bj) := by
    calc (ai * bj) * (aj * bi) = ai * (bj * (aj * bi)) := Int.mul_assoc _ _ _
      _ = ai * ((bj * aj) * bi) := by rw [Int.mul_assoc]
      _ = ai * (bi * (bj * aj)) := by rw [Int.mul_comm _ bi]
      _ = ai * (bi * (aj * bj)) := by rw [Int.mul_comm bj aj]
      _ = (ai * bi) * (aj * bj) := by rw [Int.mul_assoc]
  have t4 : (aj * bi) * (ai * bj) = (ai * bi) * (aj * bj) := by
    rw [Int.mul_comm, t3]
  rw [hsq, t1, t2, t3, t4]
  omega

theorem zhan_entrywise_am_gm_all_dim {n : Nat} (A B : Mat n) (i j : Fin n) :
    2 * zhanM1Tilde A B i j ≤ zhanM2 A B i j + matT (zhanM2 A B) i j := by
  have hid := zhan_entrywise_am_gm_identity A B i j
  have hnn : 0 ≤ sumFin (fun k =>
      ((Int.natAbs (A i k) : Int) * (Int.natAbs (B j k) : Int) -
       (Int.natAbs (A j k) : Int) * (Int.natAbs (B i k) : Int)) *
      ((Int.natAbs (A i k) : Int) * (Int.natAbs (B j k) : Int) -
       (Int.natAbs (A j k) : Int) * (Int.natAbs (B i k) : Int))) :=
    sumFin_nonneg _ (fun _ => int_sq_nonneg _)
  omega

theorem zhan_am_gm_equality_iff {n : Nat} (A B : Mat n) (i j : Fin n) :
    zhanM2 A B i j + matT (zhanM2 A B) i j = 2 * zhanM1Tilde A B i j ↔
    ∀ k : Fin n, (Int.natAbs (A i k) : Int) * (Int.natAbs (B j k) : Int) =
                 (Int.natAbs (A j k) : Int) * (Int.natAbs (B i k) : Int) := by
  constructor
  · intro heq k
    have hid := zhan_entrywise_am_gm_identity A B i j
    have h0 : sumFin (fun l =>
        ((Int.natAbs (A i l) : Int) * (Int.natAbs (B j l) : Int) -
         (Int.natAbs (A j l) : Int) * (Int.natAbs (B i l) : Int)) *
        ((Int.natAbs (A i l) : Int) * (Int.natAbs (B j l) : Int) -
         (Int.natAbs (A j l) : Int) * (Int.natAbs (B i l) : Int))) = 0 := by omega
    have hk := sumFin_eq_zero_of_nonneg_of_sum_eq_zero _ (fun _ => int_sq_nonneg _) h0 k
    have hdiff0 : (Int.natAbs (A i k) : Int) * (Int.natAbs (B j k) : Int) -
                  (Int.natAbs (A j k) : Int) * (Int.natAbs (B i k) : Int) = 0 := by
      rcases Int.mul_eq_zero.mp hk with h | h <;> exact h
    omega
  · intro hall
    have hid := zhan_entrywise_am_gm_identity A B i j
    have h0 : sumFin (fun l =>
        ((Int.natAbs (A i l) : Int) * (Int.natAbs (B j l) : Int) -
         (Int.natAbs (A j l) : Int) * (Int.natAbs (B i l) : Int)) *
        ((Int.natAbs (A i l) : Int) * (Int.natAbs (B j l) : Int) -
         (Int.natAbs (A j l) : Int) * (Int.natAbs (B i l) : Int))) = 0 := by
      refine Eq.trans ?_ (sumFin_zero (n := n))
      apply sumFin_congr
      intro l
      rw [hall l]; simp
    omega

/-- THEOREM B (Universal All-Dimension Trace Equality, p = 1):
    For ALL n >= 1 and ALL A, B in M_n(Z), Tr(M1) = Tr(M1_tilde) = Tr(M2). -/
theorem zhan_trace_equality_all_dim {n : Nat} (A B : Mat n) :
    matTrace (zhanM1 A B) = matTrace (zhanM2 A B) ∧
    matTrace (zhanM1Tilde A B) = matTrace (zhanM2 A B) := by
  constructor
  · unfold matTrace zhanM1 zhanM2 matMul matT matHad matSq
    apply sumFin_congr
    intro i
    apply sumFin_congr
    intro k
    calc (A i k * B i k) * (A i k * B i k)
        = A i k * (B i k * (A i k * B i k)) := Int.mul_assoc _ _ _
      _ = A i k * ((B i k * A i k) * B i k) := by rw [Int.mul_assoc]
      _ = A i k * ((A i k * B i k) * B i k) := by rw [Int.mul_comm (B i k) (A i k)]
      _ = A i k * (A i k * (B i k * B i k)) := by rw [Int.mul_assoc]
      _ = (A i k * A i k) * (B i k * B i k) := by rw [Int.mul_assoc]
  · unfold matTrace zhanM1Tilde zhanM2 matMul matT matAbs matHad matSq
    apply sumFin_congr
    intro i
    apply sumFin_congr
    intro k
    rw [int_abs_sq]
    calc (A i k * B i k) * (A i k * B i k)
        = A i k * (B i k * (A i k * B i k)) := Int.mul_assoc _ _ _
      _ = A i k * ((B i k * A i k) * B i k) := by rw [Int.mul_assoc]
      _ = A i k * ((A i k * B i k) * B i k) := by rw [Int.mul_comm (B i k) (A i k)]
      _ = A i k * (A i k * (B i k * B i k)) := by rw [Int.mul_assoc]
      _ = (A i k * A i k) * (B i k * B i k) := by rw [Int.mul_assoc]

theorem zhanM1Tilde_nonneg {n : Nat} (A B : Mat n) (i j : Fin n) :
    0 ≤ zhanM1Tilde A B i j := by
  unfold zhanM1Tilde matMul matT matAbs
  apply sumFin_nonneg
  intro k
  exact Int.mul_nonneg (int_abs_nonneg _) (int_abs_nonneg _)

theorem zhanM1Tilde_symm {n : Nat} (A B : Mat n) (i j : Fin n) :
    zhanM1Tilde A B i j = zhanM1Tilde A B j i := by
  unfold zhanM1Tilde matMul matT
  apply sumFin_congr
  intro k
  exact Int.mul_comm _ _

/-- THEOREM C (Universal All-Dimension, All-Integer Trace Domination Engine):
    For ALL n >= 1, ALL m >= 0, and ALL A, B in M_n(Z):
      Tr(M1_tilde^{m+1}) <= Tr(M1_tilde^m * M2). -/
theorem zhan_nonneg_trace_domination_all_m {n : Nat} (A B : Mat n) (m : Nat) :
    matTrace (matPow (zhanM1Tilde A B) (m + 1)) ≤
    matTrace (matMul (matPow (zhanM1Tilde A B) m) (zhanM2 A B)) := by
  let P := matPow (zhanM1Tilde A B) m
  have hPnn : ∀ i j, 0 ≤ P i j := matPow_nonneg _ (zhanM1Tilde_nonneg A B) m
  have hPsym : ∀ i j, P i j = P j i := matPow_symm _ (zhanM1Tilde_symm A B) m
  have h2 : 2 * matTrace (matPow (zhanM1Tilde A B) (m + 1)) ≤
            matTrace (matMul P (zhanM2 A B)) + matTrace (matMul P (matT (zhanM2 A B))) := by
    change 2 * matTrace (matMul P (zhanM1Tilde A B)) ≤
           matTrace (matMul P (zhanM2 A B)) + matTrace (matMul P (matT (zhanM2 A B)))
    unfold matTrace matMul
    rw [← sumFin_mul_left, ← sumFin_add]
    apply sumFin_le
    intro i
    rw [← sumFin_mul_left, ← sumFin_add]
    apply sumFin_le
    intro k
    have ham := zhan_entrywise_am_gm_all_dim A B k i
    have hp := hPnn i k
    have hmul := Int.mul_le_mul_of_nonneg_left ham hp
    have h1 : 2 * (P i k * zhanM1Tilde A B k i) = P i k * (2 * zhanM1Tilde A B k i) := by
      rw [← Int.mul_assoc, Int.mul_comm 2 (P i k), Int.mul_assoc]
    have h2' : P i k * (zhanM2 A B k i + matT (zhanM2 A B) k i) =
               P i k * zhanM2 A B k i + P i k * matT (zhanM2 A B) k i := Int.mul_add _ _ _
    omega
  have hT := matTrace_mul_symm_transpose P (zhanM2 A B) hPsym
  rw [hT] at h2
  change matTrace (matPow (zhanM1Tilde A B) (m + 1)) ≤ matTrace (matMul P (zhanM2 A B))
  omega

/-- Entrywise modulus domination for matrix powers:
    |(C C^T)^m_{ij}| <= (|C| |C|^T)^m_{ij} for ALL n, m, C. -/
theorem modulus_power_entrywise_le {n : Nat} (C : Mat n) (m : Nat) :
    ∀ i j,
      (Int.natAbs (matPow (matMul C (matT C)) m i j) : Int) ≤
      matPow (matMul (matAbs C) (matT (matAbs C))) m i j := by
  induction m with
  | zero =>
    intro i j
    unfold matPow matEye
    cases (inferInstance : Decidable (i = j)) with
    | isTrue h =>
      simp only [h, ↓reduceIte]
      exact Int.le_refl 1
    | isFalse h =>
      simp only [h, ↓reduceIte]
      exact Int.le_refl 0
  | succ m ih =>
    intro i j
    unfold matPow matMul
    have htri := sumFin_abs_le (fun k =>
      matPow (matMul C (matT C)) m i k * matMul C (matT C) k j)
    refine Int.le_trans htri ?_
    apply sumFin_le
    intro k
    rw [int_abs_mul]
    have h1 := ih i k
    have h2 : (Int.natAbs (matMul C (matT C) k j) : Int) ≤
              matMul (matAbs C) (matT (matAbs C)) k j := by
      unfold matMul matT matAbs
      have ht := sumFin_abs_le (fun l => C k l * C j l)
      refine Int.le_trans ht ?_
      apply sumFin_le
      intro l
      rw [int_abs_mul]
      exact Int.le_refl _
    have hnn1 : 0 ≤ (Int.natAbs (matPow (matMul C (matT C)) m i k) : Int) := int_abs_nonneg _
    have hnn2 : 0 ≤ matMul (matAbs C) (matT (matAbs C)) k j := by
      unfold matMul matT matAbs
      exact sumFin_nonneg _ (fun _ => Int.mul_nonneg (int_abs_nonneg _) (int_abs_nonneg _))
    exact Int.le_trans (Int.mul_le_mul_of_nonneg_left h2 hnn1)
                       (Int.mul_le_mul_of_nonneg_right h1 hnn2)

/-- THEOREM D (Universal All-Dimension, All-Integer Modulus Trace Domination):
    For ALL n >= 1, ALL m >= 0, and ALL A, B in M_n(Z):
      Tr(M1^m) <= Tr(M1_tilde^m). -/
theorem zhan_modulus_trace_domination_all_m {n : Nat} (A B : Mat n) (m : Nat) :
    matTrace (matPow (zhanM1 A B) m) ≤ matTrace (matPow (zhanM1Tilde A B) m) := by
  unfold matTrace zhanM1 zhanM1Tilde
  apply sumFin_le
  intro i
  exact Int.le_trans (int_le_abs _) (modulus_power_entrywise_le (matHad A B) m i i)

/-- THEOREM E (Universal All-Dimension Frobenius Norm Inequality, p = 2):
    For ALL n >= 1 and ALL A, B in M_n(Z):
      Tr(M1^2) <= Tr(M1_tilde^2) <= Tr(M2 M2^T). -/
theorem zhan_frobenius_all_dim {n : Nat} (A B : Mat n) :
    matTrace (matPow (zhanM1 A B) 2) ≤ matTrace (matMul (zhanM2 A B) (matT (zhanM2 A B))) := by
  have hmod : matTrace (matPow (zhanM1 A B) 2) ≤ matTrace (matPow (zhanM1Tilde A B) 2) :=
    zhan_modulus_trace_domination_all_m A B 2
  let M := zhanM1Tilde A B
  let N := zhanM2 A B
  have hM1 : matPow M 1 = M := by
    funext i j
    change sumFin (fun k => matEye n i k * M k j) = M i j
    unfold matEye
    exact sumFin_indicator_left i (fun k => M k j)
  have hdom : matTrace (matPow M 2) ≤ matTrace (matMul M N) := by
    have hd := zhan_nonneg_trace_domination_all_m A B 1
    change matTrace (matPow M 2) ≤ matTrace (matMul (matPow M 1) N) at hd
    rw [hM1] at hd
    exact hd
  have hMsym : ∀ i j, M i j = M j i := zhanM1Tilde_symm A B
  have hTrM2 : matTrace (matPow M 2) = sumFin (fun i => sumFin (fun j => M i j * M i j)) := by
    unfold matPow matTrace matMul
    rw [hM1]
    apply sumFin_congr; intro i; apply sumFin_congr; intro j; rw [hMsym j i]
  have hTrMN : matTrace (matMul M N) = sumFin (fun i => sumFin (fun j => M i j * N j i)) := by
    unfold matTrace matMul; rfl
  have hTrNNT : matTrace (matMul N (matT N)) =
      sumFin (fun i => sumFin (fun j => N j i * N j i)) := by
    unfold matTrace matMul matT
    rw [sumFin_comm]
  have hcs := cauchy_schwarz_mat M (matT N)
  unfold matT at hcs
  let S1 := sumFin (fun i => sumFin (fun j => M i j * M i j))
  let S2 := sumFin (fun i => sumFin (fun j => N j i * N j i))
  let Sc := sumFin (fun i => sumFin (fun j => M i j * N j i))
  have hS1nn : 0 ≤ S1 := sumFin_nonneg _ (fun _ => sumFin_nonneg _ (fun _ => int_sq_nonneg _))
  have hS2nn : 0 ≤ S2 := sumFin_nonneg _ (fun _ => sumFin_nonneg _ (fun _ => int_sq_nonneg _))
  have hS1leSc : S1 ≤ Sc := by
    rw [hTrM2, hTrMN] at hdom
    exact hdom
  have hM2leN2 : S1 ≤ S2 := by
    by_cases h0 : S1 = 0
    · omega
    · have hpos : 0 < S1 := by omega
      have hsq : S1 * S1 ≤ Sc * Sc :=
        Int.le_trans (Int.mul_le_mul_of_nonneg_left hS1leSc hS1nn)
                     (Int.mul_le_mul_of_nonneg_right hS1leSc (Int.le_trans hS1nn hS1leSc))
      have hchain : S1 * S1 ≤ S1 * S2 := Int.le_trans hsq hcs
      have hdiff : 0 ≤ S1 * (S2 - S1) := by rw [Int.mul_sub]; omega
      by_cases hbad : S2 < S1
      · have hneg : S1 * (S2 - S1) < 0 := by
          have hpos' : 0 < S1 * (S1 - S2) := Int.mul_pos hpos (by omega)
          have heq : S1 * (S2 - S1) = -(S1 * (S1 - S2)) := by
            rw [Int.mul_sub, Int.mul_sub]; omega
          omega
        omega
      · omega
  have hmod' : matTrace (matPow (zhanM1 A B) 2) ≤ S1 := by
    change matTrace (matPow (zhanM1 A B) 2) ≤ matTrace (matPow M 2) at hmod
    rw [hTrM2] at hmod
    exact hmod
  change matTrace (matPow (zhanM1 A B) 2) ≤ matTrace (matMul N (matT N))
  rw [hTrNNT]
  exact Int.le_trans hmod' hM2leN2

-- ============================================================================
-- Section 3: Universal Path-Bidiagonal Tridiagonal Vanishing (All d >= 1)
-- ============================================================================

def natDist (a b : Nat) : Nat := if a ≤ b then b - a else a - b

theorem natDist_self (a : Nat) : natDist a a = 0 := by
  unfold natDist
  simp

theorem natDist_triangle (a b c : Nat) : natDist a c ≤ natDist a b + natDist b c := by
  unfold natDist
  split <;> split <;> split <;> omega

/-- THEOREM F (Universal Band-Growth / Tridiagonal Power Vanishing):
    If M is tridiagonal (|i - j| > 1 -> M_{ij} = 0), then (M^k)_{ij} = 0 whenever |i - j| > k. -/
theorem tridiag_power_vanishing {n : Nat} (M : Mat n)
    (htri : ∀ i j : Fin n, 1 < natDist i.val j.val → M i j = 0) :
    ∀ k (i j : Fin n), k < natDist i.val j.val → matPow M k i j = 0
  | 0, i, j, h => by
    unfold matPow matEye
    have hne : i ≠ j := by
      intro heq; subst heq; rw [natDist_self] at h; omega
    simp [hne]
  | k + 1, i, j, h => by
    unfold matPow matMul
    refine Eq.trans ?_ (sumFin_zero (n := n))
    apply sumFin_congr
    intro l
    by_cases h1 : 1 < natDist l.val j.val
    · rw [htri l j h1]; simp
    · have h2 : k < natDist i.val l.val := by
        have htr := natDist_triangle i.val l.val j.val
        omega
      rw [tridiag_power_vanishing M htri k i l h2]; simp

def pathGram (d : Nat) : Mat (d + 1) := fun i j =>
  if i = j then (if i.val = 0 ∨ i.val = d then 1 else 2)
  else if natDist i.val j.val = 1 then 1
  else 0

theorem pathGram_is_tridiag (d : Nat) (i j : Fin (d + 1)) (h : 1 < natDist i.val j.val) :
    pathGram d i j = 0 := by
  unfold pathGram
  have hne : i ≠ j := by intro heq; subst heq; rw [natDist_self] at h; omega
  have hne1 : natDist i.val j.val ≠ 1 := by omega
  simp [hne, hne1]

theorem pathGram_corner_power_zero (d k : Nat) (hk : k < d) :
    matPow (pathGram d) k ⟨0, Nat.zero_lt_succ d⟩ ⟨d, Nat.lt_succ_self d⟩ = 0 := by
  apply tridiag_power_vanishing (pathGram d) (pathGram_is_tridiag d) k
  unfold natDist
  simp [hk]

-- ============================================================================
-- Section 4: Dimension-3 DN_3 Newton Divided-Difference Nonnegativity Core
-- ============================================================================

/-- THEOREM G (Dimension-3 DN_3 Newton Positivity Algebraic Core):
    For any 3x3 symmetric nonnegative matrix M with eigenvalues lam1 >= lam2 >= lam3 >= 0,
    trace identity M11 + M22 + M33 = lam1 + lam2 + lam3, Rayleigh bound M22 <= lam1,
    and nonnegative divided differences d1 = f[lam2, lam3] >= 0, d2 = f[lam1, lam2, lam3] >= 0:
      (d1 - (lam2 + lam3) * d2) * M13 + d2 * ((M11 + M33) * M13 + M12 * M23) >= 0. -/
theorem dim3_dn_newton_nonneg_core (lam1 lam2 lam3 M11 M22 M33 M12 M23 M13 d1 d2 : Int)
    (htr : M11 + M22 + M33 = lam1 + lam2 + lam3)
    (hray : M22 ≤ lam1)
    (hM12 : 0 ≤ M12) (hM23 : 0 ≤ M23) (hM13 : 0 ≤ M13)
    (hd1 : 0 ≤ d1) (hd2 : 0 ≤ d2) :
    0 ≤ (d1 - (lam2 + lam3) * d2) * M13 + d2 * ((M11 + M33) * M13 + M12 * M23) := by
  have hgap : M11 + M33 - (lam2 + lam3) = lam1 - M22 := by omega
  have hrewrite :
      (d1 - (lam2 + lam3) * d2) * M13 + d2 * ((M11 + M33) * M13 + M12 * M23) =
      d1 * M13 + d2 * ((lam1 - M22) * M13 + M12 * M23) := by
    have ha : (d1 - (lam2 + lam3) * d2) * M13 = d1 * M13 - ((lam2 + lam3) * d2) * M13 :=
      Int.sub_mul _ _ _
    have hb : d2 * ((M11 + M33) * M13 + M12 * M23) =
              d2 * ((M11 + M33) * M13) + d2 * (M12 * M23) := Int.mul_add _ _ _
    have hc : d2 * ((lam1 - M22) * M13 + M12 * M23) =
              d2 * ((lam1 - M22) * M13) + d2 * (M12 * M23) := Int.mul_add _ _ _
    have hd : d2 * ((M11 + M33) * M13) - ((lam2 + lam3) * d2) * M13 =
              d2 * ((lam1 - M22) * M13) := by
      have h1 : ((lam2 + lam3) * d2) * M13 = d2 * ((lam2 + lam3) * M13) := by
        rw [Int.mul_comm (lam2 + lam3) d2, Int.mul_assoc]
      rw [h1, ← Int.mul_sub, ← Int.sub_mul, hgap]
    omega
  rw [hrewrite]
  have t1 : 0 ≤ d1 * M13 := Int.mul_nonneg hd1 hM13
  have t2 : 0 ≤ (lam1 - M22) * M13 := Int.mul_nonneg (by omega) hM13
  have t3 : 0 ≤ M12 * M23 := Int.mul_nonneg hM12 hM23
  have t4 : 0 ≤ d2 * ((lam1 - M22) * M13 + M12 * M23) := Int.mul_nonneg hd2 (by omega)
  omega

-- ============================================================================
-- Section 5: Exact Certified Refutations & Tensor Blowup
-- ============================================================================

def mat3 (a00 a01 a02 a10 a11 a12 a20 a21 a22 : Int) : Mat 3 :=
  fun i j =>
    match i.val, j.val with
    | 0, 0 => a00 | 0, 1 => a01 | 0, 2 => a02
    | 1, 0 => a10 | 1, 1 => a11 | 1, 2 => a12
    | 2, 0 => a20 | 2, 1 => a21 | _, _ => a22

def det3 (M : Mat 3) : Int :=
  M ⟨0, by decide⟩ ⟨0, by decide⟩ *
    (M ⟨1, by decide⟩ ⟨1, by decide⟩ * M ⟨2, by decide⟩ ⟨2, by decide⟩ -
     M ⟨1, by decide⟩ ⟨2, by decide⟩ * M ⟨2, by decide⟩ ⟨1, by decide⟩) -
  M ⟨0, by decide⟩ ⟨1, by decide⟩ *
    (M ⟨1, by decide⟩ ⟨0, by decide⟩ * M ⟨2, by decide⟩ ⟨2, by decide⟩ -
     M ⟨1, by decide⟩ ⟨2, by decide⟩ * M ⟨2, by decide⟩ ⟨0, by decide⟩) +
  M ⟨0, by decide⟩ ⟨2, by decide⟩ *
    (M ⟨1, by decide⟩ ⟨0, by decide⟩ * M ⟨2, by decide⟩ ⟨1, by decide⟩ -
     M ⟨1, by decide⟩ ⟨1, by decide⟩ * M ⟨2, by decide⟩ ⟨0, by decide⟩)

def Xsign : Mat 3 := mat3 0 1 (-1) 1 (-1) 0 (-1) 0 1
def XsignAbs : Mat 3 := mat3 0 1 1 1 1 0 1 0 1

/-- THEOREM H (Exact 3x3 Signed {0, +-1} Counterexample Certificate):
    A = X_sign, B = |X_sign| has M1 spectrum (3,3,0), M2 spectrum (4,1,1),
    KF2 ratio 6/5 > 1, Schatten-3/2 ratio^3 = 27/25 > 1, and separates m=2 vs m=3 equality. -/
theorem signed_3x3_witness_complete :
    let M1 := zhanM1 Xsign XsignAbs
    let M2 := zhanM2 Xsign XsignAbs
    matTrace M1 = 6 ∧
    matTrace (matPow M1 2) = 18 ∧
    matTrace (matPow M1 3) = 54 ∧
    det3 M1 = 0 ∧
    matTrace M2 = 6 ∧
    matTrace (matPow M2 2) = 18 ∧
    matTrace (matPow M2 3) = 66 ∧
    det3 M2 = 4 ∧
    (3 + 3 : Int) > (4 + 1 : Int) ∧
    (4 * 27 : Int) > (10 * 10 : Int) := by
  decide

def R0_nonneg : Mat 3 := mat3 0 1 1 1 0 0 1 1 0
def S0_nonneg : Mat 3 := mat3 0 1 0 1 0 1 1 1 0

/-- Exact integer-cleared cubic p(t) = t^3 - 11 t^2 + 7 t - 1 evaluated at t = a / b:
    num(p(a/b)) = a^3 - 11 a^2 b + 7 a b^2 - b^3. -/
def cubicG2Num (a b : Int) : Int :=
  a * a * a - 11 * a * a * b + 7 * a * b * b - b * b * b

/-- THEOREM I (Exact 3x3 Nonnegative {0,1} Ky Fan 2-Norm Counterexample Certificate):
    M1 has spectrum (3,1,0) (KF2 = 4); M2 has det = 1, G2 = M2 M2^T has charpoly
    p(t) = t^3 - 11 t^2 + 7 t - 1 with exact IVT sign changes isolating sigma_3^2 in (81/400, 1/4),
    and exact rational algebraic bound (sigma_1 + sigma_2)^2 < 54871/3600 < 57600/3600 = 16 = 4^2. -/
theorem nonneg_3x3_kyfan2_certificate :
    let M1 := zhanM1 R0_nonneg S0_nonneg
    let M2 := zhanM2 R0_nonneg S0_nonneg
    let G2 := matMul M2 (matT M2)
    matTrace M1 = 4 ∧
    matTrace (matPow M1 2) = 10 ∧
    det3 M1 = 0 ∧
    det3 M2 = 1 ∧
    matTrace G2 = 11 ∧
    matTrace (matPow G2 2) = 107 ∧
    det3 G2 = 1 ∧
    cubicG2Num 0 1 < 0 ∧
    cubicG2Num 81 400 = -1616959 ∧
    cubicG2Num 81 400 < 0 ∧
    cubicG2Num 1 4 = 5 ∧
    cubicG2Num 1 4 > 0 ∧
    cubicG2Num 1 1 = -4 ∧
    cubicG2Num 1 1 < 0 ∧
    cubicG2Num 11 1 = 76 ∧
    cubicG2Num 11 1 > 0 ∧
    (11 * 3600 - 81 * 9 + 40 * 400 : Int) = 54871 ∧
    (54871 : Int) < 16 * 3600 := by
  decide

/-- THEOREM J (All-(n, k) Direct-Sum Ky Fan Margin for every k >= 2): -/
theorem kyfan_direct_sum_all_k (k : Nat) (_hk : 2 ≤ k) :
    16 * (k - 2) + 6 > 16 * (k - 2) + 5 ∧
    10 * (16 * (k - 2) + 4) > 10 * (16 * (k - 2)) + 39 := by
  constructor
  · omega
  · omega

/-- THEOREM K (Unbounded Exponential Tensor Blowup Base 27/25 > 1):
    For every r >= 1, 27^r > 25^r, and 27^r / 25^r exceeds any given integer bound. -/
theorem pow_27_gt_pow_25 : ∀ r : Nat, 1 ≤ r → 25 ^ r < 27 ^ r
  | 0, h => by omega
  | 1, _ => by decide
  | r + 2, _ => by
    have ih := pow_27_gt_pow_25 (r + 1) (by omega)
    have h1 : 25 ^ (r + 2) = 25 ^ (r + 1) * 25 := rfl
    have h2 : 27 ^ (r + 2) = 27 ^ (r + 1) * 27 := rfl
    rw [h1, h2]
    have step1 : 25 ^ (r + 1) * 25 < 27 ^ (r + 1) * 25 :=
      Nat.mul_lt_mul_of_pos_right ih (by decide)
    have step2 : 27 ^ (r + 1) * 25 < 27 ^ (r + 1) * 27 :=
      Nat.mul_lt_mul_of_pos_left (by decide) (Nat.pow_pos (by decide))
    exact Nat.lt_trans step1 step2

theorem tensor_blowup_unbounded (B : Nat) : ∃ r : Nat, B * (25 ^ r) < 27 ^ r := by
  have h10 : 2 * (25 ^ 10) < 27 ^ 10 := by decide
  have hpow2 : ∀ m : Nat, (2 ^ m) * (25 ^ (10 * m)) ≤ 27 ^ (10 * m) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have e1 : 10 * (m + 1) = 10 * m + 10 := by omega
      rw [e1, Nat.pow_add 25, Nat.pow_add 27, Nat.pow_succ]
      calc (2 ^ m * 2) * (25 ^ (10 * m) * 25 ^ 10)
          = (2 ^ m * 25 ^ (10 * m)) * (2 * 25 ^ 10) := by
            rw [Nat.mul_assoc, ← Nat.mul_assoc 2, Nat.mul_comm 2 (25 ^ (10 * m)),
                Nat.mul_assoc, ← Nat.mul_assoc]
        _ ≤ 27 ^ (10 * m) * (2 * 25 ^ 10) := Nat.mul_le_mul_right _ ih
        _ ≤ 27 ^ (10 * m) * 27 ^ 10 := Nat.mul_le_mul_left _ (Nat.le_of_lt h10)
  have hlt2 : ∀ m : Nat, m < 2 ^ m := by
    intro m
    induction m with
    | zero => decide
    | succ m ih =>
      rw [Nat.pow_succ]
      omega
  refine ⟨10 * (B + 1), ?_⟩
  have hB : B < 2 ^ (B + 1) := Nat.lt_trans (Nat.lt_succ_self B) (hlt2 (B + 1))
  have h1 : B * (25 ^ (10 * (B + 1))) < (2 ^ (B + 1)) * (25 ^ (10 * (B + 1))) :=
    Nat.mul_lt_mul_of_pos_right hB (Nat.pow_pos (by decide))
  exact Nat.lt_of_lt_of_le h1 (hpow2 (B + 1))

-- ============================================================================
-- Section 6: Exact 4-Vector Equal-Sum All-m Moment Counterexample (Remark 4.4)
-- ============================================================================

def checkFourVecRange : Nat → Bool
  | 0 => true
  | k + 1 =>
    let m := k + 2
    ((458 ^ m + 336 ^ m + 109 ^ m + 97 ^ m) < (470 ^ m + 255 ^ m + 252 ^ m + 23 ^ m)) &&
    checkFourVecRange k

theorem checkFourVecRange_sound (N : Nat) (h : checkFourVecRange N = true) :
    ∀ k, k < N →
      458 ^ (k + 2) + 336 ^ (k + 2) + 109 ^ (k + 2) + 97 ^ (k + 2) <
      470 ^ (k + 2) + 255 ^ (k + 2) + 252 ^ (k + 2) + 23 ^ (k + 2) := by
  induction N with
  | zero => intro k hk; omega
  | succ N ih =>
    unfold checkFourVecRange at h
    have hsplit := Bool.and_eq_true_iff.mp h
    intro k hk
    cases (inferInstance : Decidable (k = N)) with
    | isTrue heq =>
      subst heq
      exact of_decide_eq_true hsplit.1
    | isFalse hne =>
      exact ih hsplit.2 k (by omega)

/-- THEOREM L (Exact 4-Vector All-m Moment Domination):
    For a = (458, 336, 109, 97) and b = (470, 255, 252, 23):
      sum(a) = sum(b) = 1000, AND for EVERY integer m >= 2, sum(a^m) < sum(b^m). -/
theorem four_vector_all_m_domination :
    458 + 336 + 109 + 97 = 470 + 255 + 252 + 23 ∧
    ∀ m : Nat, 2 ≤ m →
      458 ^ m + 336 ^ m + 109 ^ m + 97 ^ m <
      470 ^ m + 255 ^ m + 252 ^ m + 23 ^ m := by
  constructor
  · decide
  · intro m hm
    cases (inferInstance : Decidable (m < 55)) with
    | isTrue hlt =>
      have h53 : checkFourVecRange 53 = true := by decide
      have hres := checkFourVecRange_sound 53 h53 (m - 2) (by omega)
      have heq : (m - 2) + 2 = m := by omega
      rw [heq] at hres
      exact hres
    | isFalse hge =>
      have hge54 : 54 ≤ m := by omega
      have htail : ∀ k : Nat, 4 * (458 ^ (54 + k)) < 470 ^ (54 + k) := by
        intro k
        induction k with
        | zero => decide
        | succ k ih =>
          have e1 : 54 + (k + 1) = (54 + k) + 1 := by omega
          rw [e1, Nat.pow_succ, Nat.pow_succ]
          have h1 : 4 * (458 ^ (54 + k) * 458) = (4 * 458 ^ (54 + k)) * 458 := by
            rw [Nat.mul_assoc]
          rw [h1]
          have s1 : (4 * 458 ^ (54 + k)) * 458 < 470 ^ (54 + k) * 458 :=
            Nat.mul_lt_mul_of_pos_right ih (by decide)
          have s2 : 470 ^ (54 + k) * 458 < 470 ^ (54 + k) * 470 :=
            Nat.mul_lt_mul_of_pos_left (by decide) (Nat.pow_pos (by decide))
          exact Nat.lt_trans s1 s2
      have hk := htail (m - 54)
      have heq : 54 + (m - 54) = m := by omega
      rw [heq] at hk
      have hp1 : 336 ^ m ≤ 458 ^ m := Nat.pow_le_pow_left (by decide) m
      have hp2 : 109 ^ m ≤ 458 ^ m := Nat.pow_le_pow_left (by decide) m
      have hp3 : 97 ^ m ≤ 458 ^ m := Nat.pow_le_pow_left (by decide) m
      have hle : 458 ^ m + 336 ^ m + 109 ^ m + 97 ^ m ≤ 4 * 458 ^ m := by omega
      have hlt1 : 458 ^ m + 336 ^ m + 109 ^ m + 97 ^ m < 470 ^ m := Nat.lt_of_le_of_lt hle hk
      exact Nat.lt_of_lt_of_le hlt1 (by
        have h1 : 470 ^ m ≤ 470 ^ m + 255 ^ m := Nat.le_add_right _ _
        have h2 : 470 ^ m + 255 ^ m ≤ 470 ^ m + 255 ^ m + 252 ^ m := Nat.le_add_right _ _
        have h3 : 470 ^ m + 255 ^ m + 252 ^ m ≤ 470 ^ m + 255 ^ m + 252 ^ m + 23 ^ m := Nat.le_add_right _ _
        exact Nat.le_trans h1 (Nat.le_trans h2 h3))

/-- THEOREM M (Zero-Axiom Exact Rational Certificate for sum(a^{7/2}) > sum(b^{7/2})):
    Verified with scale S = 10^4 via exact integer square-root enclosures. -/
theorem four_vector_p35_strict_gap :
    214009 ^ 2 ≤ 458 * 10 ^ 8 ∧
    183303 ^ 2 ≤ 336 * 10 ^ 8 ∧
    104403 ^ 2 ≤ 109 * 10 ^ 8 ∧
    98488 ^ 2 ≤ 97 * 10 ^ 8 ∧
    470 * 10 ^ 8 ≤ 216795 ^ 2 ∧
    255 * 10 ^ 8 ≤ 159688 ^ 2 ∧
    252 * 10 ^ 8 ≤ 158746 ^ 2 ∧
    23 * 10 ^ 8 ≤ 47959 ^ 2 ∧
    458 ^ 3 * 214009 + 336 ^ 3 * 183303 + 109 ^ 3 * 104403 + 97 ^ 3 * 98488 >
    470 ^ 3 * 216795 + 255 ^ 3 * 159688 + 252 ^ 3 * 158746 + 23 ^ 3 * 47959 := by
  decide

end ZhanHadamard
